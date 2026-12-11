# Five-row crossing certificate

This folder contains the two weighted automata and a standard-library Python tool for regenerating the complete tables. With Python 3.9 or later, run

```sh
python3 generate.py generated
python3 check.py generated
```

The first command already performs the second check. Use an empty output directory. The checker reads plain text and independently enumerates all possible responses at a single column. The Lean development proves that the finite checks imply the upper bound on actual trajectories.

## How the finite model works

Observe the ant just after each horizontal move. Consecutive observations in a five-row strip differ by one column and one row. Fix a vertical seam and record a complete right excursion by the row on which it leaves and the row on which it returns. The first row has fixed parity p and the second has the opposite parity. This gives six letters for each p.

The input word W consists of consecutive excursions. There are two shorter time intervals to consider.

* The returns and next entries pair up to give the opposite word B. For example, three letters (a,b), (c,d), (e,f) give (b,c), (d,e).
* The ordered list of all complete excursions immediately to the right of the current column forms a word C. The column keeps its five-bit paint mask throughout. The local ant rule relates W to C, allowing every child response of the correct parity.

Both derived words use the opposite parity. Even when C has many letters, it occupies a strictly shorter time interval. This allows strong induction on elapsed time. Checking the two derived words together is important. Arbitrary requests from the left can produce much longer lists than a real ant can supply.

For a word read from state 1, let its score be the sum of all edge increments plus the final value H. The terminal checks give one of two bounds. Either the primary score is at most the score for C plus `cap`, or the primary score is at most a fixed `cutoff`. The second condition accommodates short exceptional histories. The lower potential L ensures that a word with m letters has score at least `unit * m − slack`. The ratio `unit = 2 * cap` makes two crossings cost one column, up to an additive constant. Applying the same result from the other side bounds the number of crossings by the distance to the nearer end plus a constant. Summing over seams and alternating the two axes gives the leading coefficient 1/2.

## Table format

All rows are space-separated integers, with indices starting at zero. The four entries in `params.txt` give unit, cap, slack and cutoff, in order.

* `DFA.p.txt` begins each row with H and L. The remaining twelve entries are six (destination, increment) pairs. The letter for entry x and return z has index `(x // 2) * (2 + p) + z // 2`. State 1 is initial. State 0 denotes a rejected word and remains at 0.
* `Product.p.txt` has one row per reachable monitor state, with an extra copy where two kinds of histories need separate bounds. The first five entries are the current mask, previous return row (−1 at the beginning), and the three states after reading W, B and C. Next come X and Y. X bounds the accumulated increments of W minus those of C. Y bounds the accumulated increments of W, with 1000000000 denoting no finite bound. The remaining entries point to successor rows, ordered by entry port and then by the local recursion in `single`. Branches rejected by B or C need no pointer.
* The first 32 product rows are the initial states, one for each mask. For every later step the checker checks both the new mask and the three updated reader states. At the end of every prefix it tests `X + H(W) − H(C) ≤ cap` or `Y + H(W) ≤ cutoff`.

The generator uses only integer arithmetic. It groups reachable product vertices by whether they can still reach a directed cycle and whether a cycle can lead to them. Paths that pass through a cycle require the first score bound. Paths that bypass all cycles may also use the second bound. Distinguishing these histories prevents a long path from inheriting the excess of an unrelated short path. Longest-path relaxations supply X and Y. The checker only needs the resulting inequalities.

## How the automata were found

The search first represented sets of possible excursion words by finite acyclic automata. Starting with only the empty word at a closed edge, adding one column transduces the child's words through every possible initial paint mask. At depth 210 on each side of a seam, intersecting with the shifted opposite language gave a sample of possible complete words. Merging states whose accepted continuations agreed through length 21, then determinizing and minimizing, produced a candidate regular language. The product check establishes inductive closure without a width restriction.

The search then marked early prefixes of recurring patterns, including related blocks with five and nine letters. A linear program assigned transition and terminal weights. When a proposed bound failed, the active constraints of the dual program identified prefixes that needed further separation. Refining these distinctions gave the two weighted tables here. The checked integers, including the compressed tables supplied here, suffice to reconstruct the product and verify every inequality. Reproducing the exploratory search or trusting a floating-point solver is unnecessary.

## Kernel verification

The tables here use a normalization of the costs. Subtract L from the final cost H and add the change in L to each edge cost. Since the initial L is zero, the score of each accepted word stays the same by telescoping. Every edge now costs at least four. Store only the nonnegative excess and a nonnegative terminal cost, so the lower bound on the score follows directly from the representation. States with identical weighted continuations can be merged. The final certificate is checked directly and independently of those transformations.

The packed files use one natural number per line. Digits have byte values 48 through 111 and are written most significant first in base 64. Number the 24-bit slots from the low end.

* Each automaton row has the terminal cost followed by six entries. Each entry stores a 16-bit destination and the 8-bit excess over four. Destination zero rejects. The two arrays contain 32,237 and 35,276 rows.
* A product row starts with seven slots for the mask, previous port plus one, the three states, X and Y. Signed bounds are shifted by 8,388,608. The zero code for Y means unbounded. The rest of the row stores one hint per possible local response, with a placeholder where the other readers reject the response. There are 234,950 and 226,872 product rows.
* [KernelLoad](../Langton/KernelLoad.lean) emits natural-number literals for blocks of 512 rows, using a balanced lookup tree. [SharpVerifier](../Langton/SharpVerifier.lean) checks the resulting values and [SharpSound](../Langton/SharpSound.lean) proves soundness. The logic permits unused addresses to hold arbitrary values. Every required address and successor must pass the checks.
* [batches.py](batches.py) writes the proof intervals. Lean checks their endpoints, their union and every Boolean result. The generated modules contain only statements and reduction proofs.

Run [rebuild.sh](rebuild.sh) to regenerate the packed data and proof intervals in a temporary directory, verify the integers and compare the files. Run [check-growth.sh](../check-growth.sh) to do the full Lean build and axiom audit.
