"""Rebuild the bounded census using the portfolio's exact C++ source and supplementary patch."""
import argparse
import collections
import hashlib
import gzip
import json
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
STREAM_SHA256 = "c8d38c49ab8e87fee58a6ceeb619e111697480532c6824858440248206b3e32f"
WINDOW = 104


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def simulate(reads):
    """Positions and headings at all phase boundaries, starting at (0,0) facing east."""
    x, y = 0, 0
    h = 1
    positions = [(x, y)]
    headings = [h]
    directions = [(0, 1), (1, 0), (0, -1), (-1, 0)]
    for b in reads:
        h = (h + (1 if b == '0' else -1)) % 4
        dx, dy = directions[h]
        x, y = x + dx, y + dy
        positions.append((x, y))
        headings.append(h)
    return positions, headings


def stable_ranks_agree(reads, positions, dx, dy):
    # When visiting a fixed far-ahead cell, phases with greater longitudinal
    # quotient arrive in earlier epochs. Within the same epoch, phase order decides.
    groups = collections.defaultdict(list)
    for i, (x, y) in enumerate(positions[:len(reads)]):
        k, rem = divmod(x, dx)
        groups[rem, y - k * dy].append((-k, i))
    for group in groups.values():
        for rank, (_, i) in enumerate(sorted(group)):
            if int(reads[i]) != rank % 2:
                return False
    return True


def extract(raw, standard_word):
    phases = {standard_word[k:] + standard_word[:k]: k for k in range(WINDOW)}
    assert len(phases) == WINDOW
    short_rows = []
    words = []
    for line in raw.splitlines():
        if line.startswith("SHORT "):
            short_rows.append(list(map(int, line.split()[1:])))
        if line.startswith("WORD "):
            h = line.split()[1]
            assert len(h) == 26
            words.append(h)
    assert [r[0] for r in short_rows] == list(range(1, 14))
    assert len(words) == short_rows[-1][3] and words == sorted(set(words))
    wake = collections.Counter()
    candidates = set()
    passing = []
    for encoded in words:
        reads = f"{int(encoded, 16):0104b}"
        positions, headings = simulate(reads)
        for p in range(2, WINDOW + 1, 2):
            dx, dy = positions[p]
            if headings[p] != headings[0] or dx < 2 or abs(dy) > dx:
                continue
            if reads[p:] != reads[:WINDOW - p]:
                continue
            word = reads[:p]
            code = int(word[::-1], 2)
            # A period and its first p bits determine the entire observed prefix.
            assert (p, code) not in candidates
            candidates.add((p, code))
            wake[p] += 1
            if stable_ranks_agree(word, positions, dx, dy):
                assert p == WINDOW and word in phases, (p, word)
                passing.append((p, f"{code:026x}", phases[word], dx, dy))
    pairs = ''.join(f"{p}\t{code:026x}\n" for p, code in sorted(candidates)).encode('ascii')
    codes = sorted(int(f"{int(w,16):0104b}"[::-1], 2) for w in words)
    prefixes = ''.join(f"{c:026x}\n" for c in codes).encode('ascii')
    report = {
        "source_sha256": STREAM_SHA256,
        "budget_rows_fields": ["budget", "returns", "reaching_tick_104_on_right", "distinct_104_prefixes"],
        "budget_rows": short_rows,
        "prefix_list_sha256": digest(prefixes),
        "prefix_list_format": "26 lower-case hex digits per line, first read at bit 0, numeric order, LF",
        "pairs_total": len(candidates),
        "pairs_by_period": {str(k): wake[k] for k in sorted(wake)},
        "pairs_sha256": digest(pairs),
        "survivor_fields": ["period", "tsv_code", "left_cyclic_shift_of_portfolio_W", "drift_x", "drift_y"],
        "survivors": sorted(passing),
    }
    return pairs, (json.dumps(report, indent=2) + '\n').encode('ascii'), prefixes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portfolio", type=Path)
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--emit", type=Path, help="also write regenerated data to this directory")
    parser.add_argument("--emit-prefixes", type=Path, help="write uncompressed observed prefixes, bit 0 first")
    args = parser.parse_args()
    with ZipFile(args.portfolio) as bundle:
        source = bundle.read("p36/contact_stream/stream.cpp")
        control = json.loads(bundle.read("p36/contact_stream/W-control.json"))
    if digest(source) != STREAM_SHA256:
        raise ValueError("The portfolio stream.cpp has a different SHA-256.")
    with tempfile.TemporaryDirectory(prefix="langton-short-census-") as tmp:
        tmp = Path(tmp)
        (tmp / "stream.cpp").write_bytes(source)
        subprocess.run(["patch", "-p0", "-i", str(HERE / "short-stream.patch")], cwd=tmp, check=True)
        exe = tmp / "short-stream"
        subprocess.run([args.cxx, "-std=c++17", "-O3", "stream.cpp", "-o", str(exe)], cwd=tmp, check=True)
        raw = subprocess.run([str(exe), "13", "stream"], cwd=tmp, text=True, check=True, stdout=subprocess.PIPE).stdout
    pairs, report, prefixes = extract(raw, control["W"])
    files = {'candidates.tsv': pairs, 'results.json': report}
    if args.emit is not None:
        args.emit.mkdir(parents=True, exist_ok=True)
        for name, contents in files.items():
            (args.emit / name).write_bytes(contents)
        (args.emit / "prefixes.hex.gz").write_bytes(gzip.compress(prefixes, mtime=0))
    if args.emit_prefixes:
        args.emit_prefixes.write_bytes(prefixes)
    if gzip.decompress((HERE / "prefixes.hex.gz").read_bytes()) != prefixes:
        raise ValueError("Replay differs from prefixes.hex.gz")
    for name, contents in files.items():
        if contents != (HERE / name).read_bytes():
            raise ValueError(f"Replay differs from {name}")
    status = json.loads(report)
    print(f"Verified {status['budget_rows'][-1][-1]:,} distinct prefixes, "
          f"{status['pairs_total']:,} pairs and {len(status['survivors'])} canonical survivors.")


if __name__ == "__main__":
    main()
