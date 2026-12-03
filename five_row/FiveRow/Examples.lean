import FiveRow.Cell

/-!
Literal checkpoints for the two exceptional small boards. Each equality checks
ordinary single-cell turns by reduction in the kernel. The checkpoint masks
are proof hints: an incorrect one makes its local equality fail.
-/
namespace FiveRow.Cell

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def n2_t32 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 13, 14, 0, 10, 30, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 11, 3, .east⟩
private theorem n2_t32_chunk : Path (start 2) 32 n2_t32 :=
  path_of_run (by rfl)

private def n2_t64 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 17, 18, 6, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 15, 3, .east⟩
private theorem n2_t64_chunk : Path n2_t32 32 n2_t64 :=
  path_of_run (by rfl)
private theorem n2_t64_path : Path (start 2) 64 n2_t64 :=
  n2_t32_chunk.join n2_t64_chunk

private def n2_t96 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 24, 17, 19, 24, 14, 24, 10, 30, 8, 24, 13, 26], 17, 3, .east⟩
private theorem n2_t96_chunk : Path n2_t64 32 n2_t96 :=
  path_of_run (by rfl)
private theorem n2_t96_path : Path (start 2) 96 n2_t96 :=
  n2_t64_path.join n2_t96_chunk

private def n2_t128 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 22, 0, 10, 30, 8, 24, 13, 26], 19, 3, .east⟩
private theorem n2_t128_chunk : Path n2_t96 32 n2_t128 :=
  path_of_run (by rfl)
private theorem n2_t128_path : Path (start 2) 128 n2_t128 :=
  n2_t96_path.join n2_t128_chunk

private def n2_t160 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 18, 10, 14, 24, 13, 26], 21, 1, .west⟩
private theorem n2_t160_chunk : Path n2_t128 32 n2_t160 :=
  path_of_run (by rfl)
private theorem n2_t160_path : Path (start 2) 160 n2_t160 :=
  n2_t128_path.join n2_t160_chunk

private def n2_t192 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 1, 20, 0, 9, 14, 0, 13, 26], 21, 3, .east⟩
private theorem n2_t192_chunk : Path n2_t160 32 n2_t192 :=
  path_of_run (by rfl)
private theorem n2_t192_path : Path (start 2) 192 n2_t192 :=
  n2_t160_path.join n2_t192_chunk

private def n2_t224 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 1, 20, 0, 17, 7, 17, 21, 2], 25, 3, .east⟩
private theorem n2_t224_chunk : Path n2_t192 32 n2_t224 :=
  path_of_run (by rfl)
private theorem n2_t224_path : Path (start 2) 224 n2_t224 :=
  n2_t192_path.join n2_t224_chunk

private def n2_t256 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 1, 20, 0, 17, 11, 30, 22, 8], 21, 1, .west⟩
private theorem n2_t256_chunk : Path n2_t224 32 n2_t256 :=
  path_of_run (by rfl)
private theorem n2_t256_path : Path (start 2) 256 n2_t256 :=
  n2_t224_path.join n2_t256_chunk

private def n2_t288 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 1, 18, 11, 30, 10, 30, 8, 24, 22, 8], 17, 1, .east⟩
private theorem n2_t288_chunk : Path n2_t256 32 n2_t288 :=
  path_of_run (by rfl)
private theorem n2_t288_path : Path (start 2) 288 n2_t288 :=
  n2_t256_path.join n2_t288_chunk

private def n2_t320 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 12, 18, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 15, 3, .east⟩
private theorem n2_t320_chunk : Path n2_t288 32 n2_t320 :=
  path_of_run (by rfl)
private theorem n2_t320_path : Path (start 2) 320 n2_t320 :=
  n2_t288_path.join n2_t320_chunk

private def n2_t352 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 1, 20, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 9, 1, .west⟩
private theorem n2_t352_chunk : Path n2_t320 32 n2_t352 :=
  path_of_run (by rfl)
private theorem n2_t352_path : Path (start 2) 352 n2_t352 :=
  n2_t320_path.join n2_t352_chunk

private def n2_t384 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 13, 18, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 7, 3, .east⟩
private theorem n2_t384_chunk : Path n2_t352 32 n2_t384 :=
  path_of_run (by rfl)
private theorem n2_t384_path : Path (start 2) 384 n2_t384 :=
  n2_t352_path.join n2_t384_chunk

private def n2_t416 : State :=
  ⟨[22, 9, 1, 20, 24, 13, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 5, 3, .east⟩
private theorem n2_t416_chunk : Path n2_t384 32 n2_t416 :=
  path_of_run (by rfl)
private theorem n2_t416_path : Path (start 2) 416 n2_t416 :=
  n2_t384_path.join n2_t416_chunk

private def n2_t448 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 12, 14, 0, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 7, 3, .east⟩
private theorem n2_t448_chunk : Path n2_t416 32 n2_t448 :=
  path_of_run (by rfl)
private theorem n2_t448_path : Path (start 2) 448 n2_t448 :=
  n2_t416_path.join n2_t448_chunk

private def n2_t480 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 17, 22, 7, 11, 30, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 11, 3, .east⟩
private theorem n2_t480_chunk : Path n2_t448 32 n2_t480 :=
  path_of_run (by rfl)
private theorem n2_t480_path : Path (start 2) 480 n2_t480 :=
  n2_t448_path.join n2_t480_chunk

private def n2_t512 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 25, 21, 14, 0, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 11, 3, .west⟩
private theorem n2_t512_chunk : Path n2_t480 32 n2_t512 :=
  path_of_run (by rfl)
private theorem n2_t512_path : Path (start 2) 512 n2_t512 :=
  n2_t480_path.join n2_t512_chunk

private def n2_t544 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 9, 10, 6, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 13, 3, .east⟩
private theorem n2_t544_chunk : Path n2_t512 32 n2_t544 :=
  path_of_run (by rfl)
private theorem n2_t544_path : Path (start 2) 544 n2_t544 :=
  n2_t512_path.join n2_t544_chunk

private def n2_t576 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 1, 20, 24, 17, 22, 24, 11, 24, 10, 30, 8, 24, 22, 8], 17, 3, .east⟩
private theorem n2_t576_chunk : Path n2_t544 32 n2_t576 :=
  path_of_run (by rfl)
private theorem n2_t576_path : Path (start 2) 576 n2_t576 :=
  n2_t544_path.join n2_t576_chunk

private def n2_t608 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 31, 17, 11, 0, 10, 30, 8, 24, 22, 8], 17, 3, .west⟩
private theorem n2_t608_chunk : Path n2_t576 32 n2_t608 :=
  path_of_run (by rfl)
private theorem n2_t608_path : Path (start 2) 608 n2_t608 :=
  n2_t576_path.join n2_t608_chunk

private def n2_t640 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 18, 10, 14, 24, 22, 8], 21, 1, .west⟩
private theorem n2_t640_chunk : Path n2_t608 32 n2_t640 :=
  path_of_run (by rfl)
private theorem n2_t640_path : Path (start 2) 640 n2_t640 :=
  n2_t608_path.join n2_t640_chunk

private def n2_t672 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 8, 24, 23, 9, 14, 24, 22, 8], 17, 1, .west⟩
private theorem n2_t672_chunk : Path n2_t640 32 n2_t672 :=
  path_of_run (by rfl)
private theorem n2_t672_path : Path (start 2) 672 n2_t672 :=
  n2_t640_path.join n2_t672_chunk

private def n2_t704 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 1, 20, 12, 18, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 15, 3, .east⟩
private theorem n2_t704_chunk : Path n2_t672 32 n2_t704 :=
  path_of_run (by rfl)
private theorem n2_t704_path : Path (start 2) 704 n2_t704 :=
  n2_t672_path.join n2_t704_chunk

private def n2_t736 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 1, 20, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 9, 1, .west⟩
private theorem n2_t736_chunk : Path n2_t704 32 n2_t736 :=
  path_of_run (by rfl)
private theorem n2_t736_path : Path (start 2) 736 n2_t736 :=
  n2_t704_path.join n2_t736_chunk

private def n2_t768 : State :=
  ⟨[22, 9, 1, 20, 12, 19, 11, 30, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 5, 3, .east⟩
private theorem n2_t768_chunk : Path n2_t736 32 n2_t768 :=
  path_of_run (by rfl)
private theorem n2_t768_path : Path (start 2) 768 n2_t768 :=
  n2_t736_path.join n2_t768_chunk

private def n2_t800 : State :=
  ⟨[16, 12, 14, 24, 10, 31, 11, 30, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 1, 1, .west⟩
private theorem n2_t800_chunk : Path n2_t768 32 n2_t800 :=
  path_of_run (by rfl)
private theorem n2_t800_path : Path (start 2) 800 n2_t800 :=
  n2_t768_path.join n2_t800_chunk

private def n2_t832 : State :=
  ⟨[4, 18, 31, 9, 10, 31, 11, 30, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 3, 3, .east⟩
private theorem n2_t832_chunk : Path n2_t800 32 n2_t832 :=
  path_of_run (by rfl)
private theorem n2_t832_path : Path (start 2) 832 n2_t832 :=
  n2_t800_path.join n2_t832_chunk

private def n2_t864 : State :=
  ⟨[4, 18, 7, 17, 18, 14, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 5, 1, .west⟩
private theorem n2_t864_chunk : Path n2_t832 32 n2_t864 :=
  path_of_run (by rfl)
private theorem n2_t864_path : Path (start 2) 864 n2_t864 :=
  n2_t832_path.join n2_t864_chunk

private def n2_t896 : State :=
  ⟨[4, 18, 1, 20, 0, 13, 14, 0, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 5, 3, .east⟩
private theorem n2_t896_chunk : Path n2_t864 32 n2_t896 :=
  path_of_run (by rfl)
private theorem n2_t896_path : Path (start 2) 896 n2_t896 :=
  n2_t864_path.join n2_t896_chunk

private def n2_t928 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 19, 0, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 9, 3, .east⟩
private theorem n2_t928_chunk : Path n2_t896 32 n2_t928 :=
  path_of_run (by rfl)
private theorem n2_t928_path : Path (start 2) 928 n2_t928 :=
  n2_t896_path.join n2_t928_chunk

private def n2_t960 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 7, 20, 22, 8, 8, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 11, 1, .west⟩
private theorem n2_t960_chunk : Path n2_t928 32 n2_t960 :=
  path_of_run (by rfl)
private theorem n2_t960_path : Path (start 2) 960 n2_t960 :=
  n2_t928_path.join n2_t960_chunk

private def n2_t992 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 22, 0, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 13, 3, .east⟩
private theorem n2_t992_chunk : Path n2_t960 32 n2_t992 :=
  path_of_run (by rfl)
private theorem n2_t992_path : Path (start 2) 992 n2_t992 :=
  n2_t960_path.join n2_t992_chunk

private def n2_t1024 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 18, 10, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 15, 1, .west⟩
private theorem n2_t1024_chunk : Path n2_t992 32 n2_t1024 :=
  path_of_run (by rfl)
private theorem n2_t1024_path : Path (start 2) 1024 n2_t1024 :=
  n2_t992_path.join n2_t1024_chunk

private def n2_t1056 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 1, 20, 0, 9, 14, 0, 14, 24, 23, 9, 14, 24, 22, 8], 15, 3, .east⟩
private theorem n2_t1056_chunk : Path n2_t1024 32 n2_t1056 :=
  path_of_run (by rfl)
private theorem n2_t1056_path : Path (start 2) 1056 n2_t1056 :=
  n2_t1024_path.join n2_t1056_chunk

private def n2_t1088 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 1, 20, 0, 17, 7, 17, 22, 0, 23, 9, 14, 24, 22, 8], 19, 3, .east⟩
private theorem n2_t1088_chunk : Path n2_t1056 32 n2_t1088 :=
  path_of_run (by rfl)
private theorem n2_t1088_path : Path (start 2) 1088 n2_t1088 :=
  n2_t1056_path.join n2_t1088_chunk

private def n2_t1103 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 1, 20, 0, 17, 7, 17, 31, 17, 7, 9, 14, 24, 22, 8], 20, 5, .north⟩
private theorem n2_t1103_chunk : Path n2_t1088 15 n2_t1103 :=
  path_of_run (by rfl)
private theorem n2_t1103_path : Path (start 2) 1103 n2_t1103 :=
  n2_t1088_path.join n2_t1103_chunk

/-- The first exterior pose of the 26-column board, counted in cell updates. -/
theorem first_exit_2 : FirstExitAt (start 2) 1103 20 5 .north :=
  ⟨n2_t1103, n2_t1103_path, rfl, rfl, rfl, rfl⟩

private def n3_t32 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 13, 14, 0, 10, 30, 11, 30, 14, 24, 14, 24, 10, 30, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 19, 3, .east⟩
private theorem n3_t32_chunk : Path (start 3) 32 n3_t32 :=
  path_of_run (by rfl)

private def n3_t64 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 7, 17, 18, 6, 11, 30, 14, 24, 14, 24, 10, 30, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 23, 3, .east⟩
private theorem n3_t64_chunk : Path n3_t32 32 n3_t64 :=
  path_of_run (by rfl)
private theorem n3_t64_path : Path (start 3) 64 n3_t64 :=
  n3_t32_chunk.join n3_t64_chunk

private def n3_t96 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 24, 17, 19, 24, 14, 24, 14, 24, 10, 30, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 25, 3, .east⟩
private theorem n3_t96_chunk : Path n3_t64 32 n3_t96 :=
  path_of_run (by rfl)
private theorem n3_t96_path : Path (start 3) 96 n3_t96 :=
  n3_t64_path.join n3_t96_chunk

private def n3_t128 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 22, 0, 14, 24, 10, 30, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 27, 3, .east⟩
private theorem n3_t128_chunk : Path n3_t96 32 n3_t128 :=
  path_of_run (by rfl)
private theorem n3_t128_path : Path (start 3) 128 n3_t128 :=
  n3_t96_path.join n3_t128_chunk

private def n3_t160 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 16, 12, 10, 30, 11, 30, 14, 24, 10, 30, 8, 24, 13, 26], 29, 1, .east⟩
private theorem n3_t160_chunk : Path n3_t128 32 n3_t160 :=
  path_of_run (by rfl)
private theorem n3_t160_path : Path (start 3) 160 n3_t160 :=
  n3_t128_path.join n3_t160_chunk

private def n3_t192 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 7, 17, 18, 10, 11, 24, 14, 24, 10, 30, 8, 24, 13, 26], 31, 1, .west⟩
private theorem n3_t192_chunk : Path n3_t160 32 n3_t192 :=
  path_of_run (by rfl)
private theorem n3_t192_path : Path (start 3) 192 n3_t192 :=
  n3_t160_path.join n3_t192_chunk

private def n3_t224 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 9, 11, 0, 14, 24, 10, 30, 8, 24, 13, 26], 31, 3, .east⟩
private theorem n3_t224_chunk : Path n3_t192 32 n3_t224 :=
  path_of_run (by rfl)
private theorem n3_t224_path : Path (start 3) 224 n3_t224 :=
  n3_t192_path.join n3_t224_chunk

private def n3_t256 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 17, 7, 20, 19, 15, 10, 30, 8, 24, 13, 26], 35, 1, .east⟩
private theorem n3_t256_chunk : Path n3_t224 32 n3_t256 :=
  path_of_run (by rfl)
private theorem n3_t256_path : Path (start 3) 256 n3_t256 :=
  n3_t224_path.join n3_t256_chunk

private def n3_t288 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 17, 7, 20, 7, 23, 23, 9, 14, 24, 13, 26], 35, 1, .west⟩
private theorem n3_t288_chunk : Path n3_t256 32 n3_t288 :=
  path_of_run (by rfl)
private theorem n3_t288_path : Path (start 3) 288 n3_t288 :=
  n3_t256_path.join n3_t288_chunk

private def n3_t320 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 17, 7, 20, 1, 20, 0, 17, 16, 12, 13, 26], 39, 1, .east⟩
private theorem n3_t320_chunk : Path n3_t288 32 n3_t320 :=
  path_of_run (by rfl)
private theorem n3_t320_path : Path (start 3) 320 n3_t320 :=
  n3_t288_path.join n3_t320_chunk

private def n3_t352 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 17, 7, 20, 1, 20, 0, 17, 7, 23, 21, 14], 41, 1, .east⟩
private theorem n3_t352_chunk : Path n3_t320 32 n3_t352 :=
  path_of_run (by rfl)
private theorem n3_t352_path : Path (start 3) 352 n3_t352 :=
  n3_t320_path.join n3_t352_chunk

private def n3_t384 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 17, 7, 20, 1, 20, 0, 23, 11, 24, 22, 8], 37, 1, .west⟩
private theorem n3_t384_chunk : Path n3_t352 32 n3_t384 :=
  path_of_run (by rfl)
private theorem n3_t384_path : Path (start 3) 384 n3_t384 :=
  n3_t352_path.join n3_t384_chunk

private def n3_t416 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 1, 20, 0, 17, 1, 20, 11, 24, 10, 30, 8, 24, 22, 8], 33, 1, .west⟩
private theorem n3_t416_chunk : Path n3_t384 32 n3_t416 :=
  path_of_run (by rfl)
private theorem n3_t416_path : Path (start 3) 416 n3_t416 :=
  n3_t384_path.join n3_t416_chunk

private def n3_t448 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 7, 17, 13, 18, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 29, 3, .east⟩
private theorem n3_t448_chunk : Path n3_t416 32 n3_t448 :=
  path_of_run (by rfl)
private theorem n3_t448_path : Path (start 3) 448 n3_t448 :=
  n3_t416_path.join n3_t448_chunk

private def n3_t480 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 20, 11, 30, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 25, 1, .west⟩
private theorem n3_t480_chunk : Path n3_t448 32 n3_t480 :=
  path_of_run (by rfl)
private theorem n3_t480_path : Path (start 3) 480 n3_t480 :=
  n3_t448_path.join n3_t480_chunk

private def n3_t512 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 7, 23, 1, 21, 1, 20, 0, 20, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 23, 1, .west⟩
private theorem n3_t512_chunk : Path n3_t480 32 n3_t512 :=
  path_of_run (by rfl)
private theorem n3_t512_path : Path (start 3) 512 n3_t512 :=
  n3_t480_path.join n3_t512_chunk

private def n3_t544 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 7, 17, 1, 18, 8, 31, 11, 30, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 17, 1, .east⟩
private theorem n3_t544_chunk : Path n3_t512 32 n3_t544 :=
  path_of_run (by rfl)
private theorem n3_t544_path : Path (start 3) 544 n3_t544 :=
  n3_t512_path.join n3_t544_chunk

private def n3_t576 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 7, 17, 1, 20, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 15, 1, .west⟩
private theorem n3_t576_chunk : Path n3_t544 32 n3_t576 :=
  path_of_run (by rfl)
private theorem n3_t576_path : Path (start 3) 576 n3_t576 :=
  n3_t544_path.join n3_t576_chunk

private def n3_t608 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 17, 22, 8, 13, 18, 14, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 13, 3, .east⟩
private theorem n3_t608_chunk : Path n3_t576 32 n3_t608 :=
  path_of_run (by rfl)
private theorem n3_t608_path : Path (start 3) 608 n3_t608 :=
  n3_t576_path.join n3_t608_chunk

private def n3_t640 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 13, 11, 0, 14, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 11, 3, .east⟩
private theorem n3_t640_chunk : Path n3_t608 32 n3_t640 :=
  path_of_run (by rfl)
private theorem n3_t640_path : Path (start 3) 640 n3_t640 :=
  n3_t608_path.join n3_t640_chunk

private def n3_t672 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 19, 15, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 15, 1, .east⟩
private theorem n3_t672_chunk : Path n3_t640 32 n3_t672 :=
  path_of_run (by rfl)
private theorem n3_t672_path : Path (start 3) 672 n3_t672 :=
  n3_t640_path.join n3_t672_chunk

private def n3_t704 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 31, 9, 14, 31, 11, 30, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 17, 3, .east⟩
private theorem n3_t704_chunk : Path n3_t672 32 n3_t704 :=
  path_of_run (by rfl)
private theorem n3_t704_path : Path (start 3) 704 n3_t704 :=
  n3_t672_path.join n3_t704_chunk

private def n3_t736 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 17, 22, 14, 14, 24, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 19, 1, .west⟩
private theorem n3_t736_chunk : Path n3_t704 32 n3_t736 :=
  path_of_run (by rfl)
private theorem n3_t736_path : Path (start 3) 736 n3_t736 :=
  n3_t704_path.join n3_t736_chunk

private def n3_t768 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 19, 15, 10, 30, 8, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 21, 1, .east⟩
private theorem n3_t768_chunk : Path n3_t736 32 n3_t768 :=
  path_of_run (by rfl)
private theorem n3_t768_path : Path (start 3) 768 n3_t768 :=
  n3_t736_path.join n3_t768_chunk

private def n3_t800 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 7, 23, 23, 9, 14, 24, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 21, 1, .west⟩
private theorem n3_t800_chunk : Path n3_t768 32 n3_t800 :=
  path_of_run (by rfl)
private theorem n3_t800_path : Path (start 3) 800 n3_t800 :=
  n3_t768_path.join n3_t800_chunk

private def n3_t832 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 16, 12, 11, 24, 14, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 25, 1, .east⟩
private theorem n3_t832_chunk : Path n3_t800 32 n3_t832 :=
  path_of_run (by rfl)
private theorem n3_t832_path : Path (start 3) 832 n3_t832 :=
  n3_t800_path.join n3_t832_chunk

private def n3_t864 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 31, 20, 22, 24, 10, 30, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 29, 3, .east⟩
private theorem n3_t864_chunk : Path n3_t832 32 n3_t864 :=
  path_of_run (by rfl)
private theorem n3_t864_path : Path (start 3) 864 n3_t864 :=
  n3_t832_path.join n3_t864_chunk

private def n3_t896 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 31, 17, 10, 6, 8, 24, 11, 24, 10, 30, 8, 24, 22, 8], 29, 3, .west⟩
private theorem n3_t896_chunk : Path n3_t864 32 n3_t896 :=
  path_of_run (by rfl)
private theorem n3_t896_path : Path (start 3) 896 n3_t896 :=
  n3_t864_path.join n3_t896_chunk

private def n3_t928 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 1, 20, 24, 9, 14, 24, 11, 24, 10, 30, 8, 24, 22, 8], 31, 3, .east⟩
private theorem n3_t928_chunk : Path n3_t896 32 n3_t928 :=
  path_of_run (by rfl)
private theorem n3_t928_path : Path (start 3) 928 n3_t928 :=
  n3_t896_path.join n3_t928_chunk

private def n3_t960 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 1, 20, 0, 17, 31, 17, 19, 24, 10, 30, 8, 24, 22, 8], 35, 3, .east⟩
private theorem n3_t960_chunk : Path n3_t928 32 n3_t960 :=
  path_of_run (by rfl)
private theorem n3_t960_path : Path (start 3) 960 n3_t960 :=
  n3_t928_path.join n3_t960_chunk

private def n3_t992 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 1, 20, 0, 17, 7, 17, 7, 20, 18, 6, 8, 24, 22, 8], 37, 3, .east⟩
private theorem n3_t992_chunk : Path n3_t960 32 n3_t992 :=
  path_of_run (by rfl)
private theorem n3_t992_path : Path (start 3) 992 n3_t992 :=
  n3_t960_path.join n3_t992_chunk

private def n3_t1024 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 1, 20, 0, 17, 7, 23, 11, 24, 23, 9, 14, 24, 22, 8], 33, 1, .west⟩
private theorem n3_t1024_chunk : Path n3_t992 32 n3_t1024 :=
  path_of_run (by rfl)
private theorem n3_t1024_path : Path (start 3) 1024 n3_t1024 :=
  n3_t992_path.join n3_t1024_chunk

private def n3_t1056 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 20, 1, 20, 0, 20, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 31, 1, .west⟩
private theorem n3_t1056_chunk : Path n3_t1024 32 n3_t1056 :=
  path_of_run (by rfl)
private theorem n3_t1056_path : Path (start 3) 1056 n3_t1056 :=
  n3_t1024_path.join n3_t1056_chunk

private def n3_t1088 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 13, 18, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 27, 3, .east⟩
private theorem n3_t1088_chunk : Path n3_t1056 32 n3_t1088 :=
  path_of_run (by rfl)
private theorem n3_t1088_path : Path (start 3) 1088 n3_t1088 :=
  n3_t1056_path.join n3_t1088_chunk

private def n3_t1120 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 1, 21, 1, 20, 0, 17, 11, 30, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 23, 1, .west⟩
private theorem n3_t1120_chunk : Path n3_t1088 32 n3_t1120 :=
  path_of_run (by rfl)
private theorem n3_t1120_path : Path (start 3) 1120 n3_t1120 :=
  n3_t1088_path.join n3_t1120_chunk

private def n3_t1152 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 17, 7, 23, 13, 19, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 19, 3, .east⟩
private theorem n3_t1152_chunk : Path n3_t1120 32 n3_t1152 :=
  path_of_run (by rfl)
private theorem n3_t1152_path : Path (start 3) 1152 n3_t1152 :=
  n3_t1120_path.join n3_t1152_chunk

private def n3_t1184 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 7, 20, 7, 23, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 15, 1, .west⟩
private theorem n3_t1184_chunk : Path n3_t1152 32 n3_t1184 :=
  path_of_run (by rfl)
private theorem n3_t1184_path : Path (start 3) 1184 n3_t1184 :=
  n3_t1152_path.join n3_t1184_chunk

private def n3_t1216 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 7, 23, 1, 21, 1, 20, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 13, 1, .west⟩
private theorem n3_t1216_chunk : Path n3_t1184 32 n3_t1216 :=
  path_of_run (by rfl)
private theorem n3_t1216_path : Path (start 3) 1216 n3_t1216 :=
  n3_t1184_path.join n3_t1216_chunk

private def n3_t1248 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 7, 17, 13, 18, 14, 31, 11, 30, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 9, 3, .east⟩
private theorem n3_t1248_chunk : Path n3_t1216 32 n3_t1248 :=
  path_of_run (by rfl)
private theorem n3_t1248_path : Path (start 3) 1248 n3_t1248 :=
  n3_t1216_path.join n3_t1248_chunk

private def n3_t1280 : State :=
  ⟨[22, 9, 7, 17, 18, 8, 11, 30, 14, 24, 14, 31, 11, 30, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 5, 1, .west⟩
private theorem n3_t1280_chunk : Path n3_t1248 32 n3_t1280 :=
  path_of_run (by rfl)
private theorem n3_t1280_path : Path (start 3) 1280 n3_t1280 :=
  n3_t1248_path.join n3_t1280_chunk

private def n3_t1312 : State :=
  ⟨[22, 9, 1, 20, 24, 21, 19, 24, 14, 24, 14, 31, 11, 30, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 7, 3, .east⟩
private theorem n3_t1312_chunk : Path n3_t1280 32 n3_t1312 :=
  path_of_run (by rfl)
private theorem n3_t1312_path : Path (start 3) 1312 n3_t1312 :=
  n3_t1280_path.join n3_t1312_chunk

private def n3_t1344 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 22, 0, 14, 31, 11, 30, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 9, 3, .east⟩
private theorem n3_t1344_chunk : Path n3_t1312 32 n3_t1344 :=
  path_of_run (by rfl)
private theorem n3_t1344_path : Path (start 3) 1344 n3_t1344 :=
  n3_t1312_path.join n3_t1344_chunk

private def n3_t1376 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 17, 22, 11, 13, 30, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 13, 1, .east⟩
private theorem n3_t1376_chunk : Path n3_t1344 32 n3_t1376 :=
  path_of_run (by rfl)
private theorem n3_t1376_path : Path (start 3) 1376 n3_t1376 :=
  n3_t1344_path.join n3_t1376_chunk

private def n3_t1408 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 13, 14, 0, 11, 24, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 11, 3, .east⟩
private theorem n3_t1408_chunk : Path n3_t1376 32 n3_t1408 :=
  path_of_run (by rfl)
private theorem n3_t1408_path : Path (start 3) 1408 n3_t1408 :=
  n3_t1376_path.join n3_t1408_chunk

private def n3_t1440 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 19, 0, 14, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 15, 3, .east⟩
private theorem n3_t1440_chunk : Path n3_t1408 32 n3_t1440 :=
  path_of_run (by rfl)
private theorem n3_t1440_path : Path (start 3) 1440 n3_t1440 :=
  n3_t1408_path.join n3_t1440_chunk

private def n3_t1472 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 31, 9, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 17, 3, .east⟩
private theorem n3_t1472_chunk : Path n3_t1440 32 n3_t1472 :=
  path_of_run (by rfl)
private theorem n3_t1472_path : Path (start 3) 1472 n3_t1472 :=
  n3_t1440_path.join n3_t1472_chunk

private def n3_t1504 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 17, 22, 14, 14, 24, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 19, 1, .west⟩
private theorem n3_t1504_chunk : Path n3_t1472 32 n3_t1504 :=
  path_of_run (by rfl)
private theorem n3_t1504_path : Path (start 3) 1504 n3_t1504 :=
  n3_t1472_path.join n3_t1504_chunk

private def n3_t1536 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 19, 15, 10, 30, 8, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 21, 1, .east⟩
private theorem n3_t1536_chunk : Path n3_t1504 32 n3_t1536 :=
  path_of_run (by rfl)
private theorem n3_t1536_path : Path (start 3) 1536 n3_t1536 :=
  n3_t1504_path.join n3_t1536_chunk

private def n3_t1568 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 7, 23, 23, 9, 14, 24, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 21, 1, .west⟩
private theorem n3_t1568_chunk : Path n3_t1536 32 n3_t1568 :=
  path_of_run (by rfl)
private theorem n3_t1568_path : Path (start 3) 1568 n3_t1568 :=
  n3_t1536_path.join n3_t1568_chunk

private def n3_t1600 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 16, 12, 14, 24, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 25, 1, .east⟩
private theorem n3_t1600_chunk : Path n3_t1568 32 n3_t1600 :=
  path_of_run (by rfl)
private theorem n3_t1600_path : Path (start 3) 1600 n3_t1600 :=
  n3_t1568_path.join n3_t1600_chunk

private def n3_t1632 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 19, 15, 11, 24, 10, 30, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 27, 1, .east⟩
private theorem n3_t1632_chunk : Path n3_t1600 32 n3_t1632 :=
  path_of_run (by rfl)
private theorem n3_t1632_path : Path (start 3) 1632 n3_t1632 :=
  n3_t1600_path.join n3_t1632_chunk

private def n3_t1664 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 17, 31, 20, 10, 6, 8, 24, 14, 24, 23, 9, 14, 24, 22, 8], 29, 3, .west⟩
private theorem n3_t1664_chunk : Path n3_t1632 32 n3_t1664 :=
  path_of_run (by rfl)
private theorem n3_t1664_path : Path (start 3) 1664 n3_t1664 :=
  n3_t1632_path.join n3_t1664_chunk

private def n3_t1696 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 7, 17, 7, 17, 11, 30, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 27, 1, .west⟩
private theorem n3_t1696_chunk : Path n3_t1664 32 n3_t1696 :=
  path_of_run (by rfl)
private theorem n3_t1696_path : Path (start 3) 1696 n3_t1696 :=
  n3_t1664_path.join n3_t1696_chunk

private def n3_t1728 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 1, 20, 0, 17, 7, 23, 13, 30, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 27, 1, .east⟩
private theorem n3_t1728_chunk : Path n3_t1696 32 n3_t1728 :=
  path_of_run (by rfl)
private theorem n3_t1728_path : Path (start 3) 1728 n3_t1728 :=
  n3_t1696_path.join n3_t1728_chunk

private def n3_t1760 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 23, 1, 21, 1, 20, 0, 23, 11, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 23, 1, .west⟩
private theorem n3_t1760_chunk : Path n3_t1728 32 n3_t1760 :=
  path_of_run (by rfl)
private theorem n3_t1760_path : Path (start 3) 1760 n3_t1760 :=
  n3_t1728_path.join n3_t1760_chunk

private def n3_t1792 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 7, 20, 7, 20, 8, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 17, 1, .west⟩
private theorem n3_t1792_chunk : Path n3_t1760 32 n3_t1792 :=
  path_of_run (by rfl)
private theorem n3_t1792_path : Path (start 3) 1792 n3_t1792 :=
  n3_t1760_path.join n3_t1792_chunk

private def n3_t1824 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 7, 17, 13, 18, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 15, 3, .east⟩
private theorem n3_t1824_chunk : Path n3_t1792 32 n3_t1824 :=
  path_of_run (by rfl)
private theorem n3_t1824_path : Path (start 3) 1824 n3_t1824 :=
  n3_t1792_path.join n3_t1824_chunk

private def n3_t1856 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 7, 20, 7, 23, 1, 21, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 11, 1, .west⟩
private theorem n3_t1856_chunk : Path n3_t1824 32 n3_t1856 :=
  path_of_run (by rfl)
private theorem n3_t1856_path : Path (start 3) 1856 n3_t1856 :=
  n3_t1824_path.join n3_t1856_chunk

private def n3_t1888 : State :=
  ⟨[22, 9, 1, 20, 0, 21, 1, 18, 11, 30, 14, 31, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 7, 1, .east⟩
private theorem n3_t1888_chunk : Path n3_t1856 32 n3_t1888 :=
  path_of_run (by rfl)
private theorem n3_t1888_path : Path (start 3) 1888 n3_t1888 :=
  n3_t1856_path.join n3_t1888_chunk

private def n3_t1920 : State :=
  ⟨[22, 9, 11, 30, 10, 31, 11, 30, 11, 24, 14, 31, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 1, 1, .west⟩
private theorem n3_t1920_chunk : Path n3_t1888 32 n3_t1920 :=
  path_of_run (by rfl)
private theorem n3_t1920_path : Path (start 3) 1920 n3_t1920 :=
  n3_t1888_path.join n3_t1920_chunk

private def n3_t1952 : State :=
  ⟨[28, 18, 14, 0, 10, 31, 11, 30, 11, 24, 14, 31, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 1, 3, .west⟩
private theorem n3_t1952_chunk : Path n3_t1920 32 n3_t1952 :=
  path_of_run (by rfl)
private theorem n3_t1952_path : Path (start 3) 1952 n3_t1952 :=
  n3_t1920_path.join n3_t1952_chunk

private def n3_t1984 : State :=
  ⟨[4, 18, 7, 9, 10, 7, 11, 30, 11, 24, 14, 31, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 3, 3, .east⟩
private theorem n3_t1984_chunk : Path n3_t1952 32 n3_t1984 :=
  path_of_run (by rfl)
private theorem n3_t1984_path : Path (start 3) 1984 n3_t1984 :=
  n3_t1952_path.join n3_t1984_chunk

private def n3_t2016 : State :=
  ⟨[4, 18, 7, 20, 20, 13, 14, 24, 11, 24, 14, 31, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 3, 1, .west⟩
private theorem n3_t2016_chunk : Path n3_t1984 32 n3_t2016 :=
  path_of_run (by rfl)
private theorem n3_t2016_path : Path (start 3) 2016 n3_t2016 :=
  n3_t1984_path.join n3_t2016_chunk

private def n3_t2048 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 19, 15, 11, 24, 14, 31, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 7, 1, .east⟩
private theorem n3_t2048_chunk : Path n3_t2016 32 n3_t2048 :=
  path_of_run (by rfl)
private theorem n3_t2048_path : Path (start 3) 2048 n3_t2048 :=
  n3_t2016_path.join n3_t2048_chunk

private def n3_t2080 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 31, 20, 14, 7, 11, 30, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 9, 3, .west⟩
private theorem n3_t2080_chunk : Path n3_t2048 32 n3_t2080 :=
  path_of_run (by rfl)
private theorem n3_t2080_path : Path (start 3) 2080 n3_t2080 :=
  n3_t2048_path.join n3_t2080_chunk

private def n3_t2112 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 18, 21, 13, 14, 24, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 9, 1, .east⟩
private theorem n3_t2112_chunk : Path n3_t2080 32 n3_t2112 :=
  path_of_run (by rfl)
private theorem n3_t2112_path : Path (start 3) 2112 n3_t2112 :=
  n3_t2080_path.join n3_t2112_chunk

private def n3_t2144 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 31, 9, 14, 24, 11, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 13, 3, .east⟩
private theorem n3_t2144_chunk : Path n3_t2112 32 n3_t2144 :=
  path_of_run (by rfl)
private theorem n3_t2144_path : Path (start 3) 2144 n3_t2144 :=
  n3_t2112_path.join n3_t2144_chunk

private def n3_t2176 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 31, 17, 19, 24, 14, 31, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 17, 3, .east⟩
private theorem n3_t2176_chunk : Path n3_t2144 32 n3_t2176 :=
  path_of_run (by rfl)
private theorem n3_t2176_path : Path (start 3) 2176 n3_t2176 :=
  n3_t2144_path.join n3_t2176_chunk

private def n3_t2208 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 7, 20, 22, 7, 11, 30, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 19, 3, .east⟩
private theorem n3_t2208_chunk : Path n3_t2176 32 n3_t2208 :=
  path_of_run (by rfl)
private theorem n3_t2208_path : Path (start 3) 2208 n3_t2208 :=
  n3_t2176_path.join n3_t2208_chunk

private def n3_t2240 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 1, 20, 25, 21, 22, 24, 10, 30, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 21, 3, .east⟩
private theorem n3_t2240_chunk : Path n3_t2208 32 n3_t2240 :=
  path_of_run (by rfl)
private theorem n3_t2240_path : Path (start 3) 2240 n3_t2240 :=
  n3_t2208_path.join n3_t2240_chunk

private def n3_t2272 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 1, 20, 1, 21, 31, 17, 10, 6, 8, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 21, 3, .west⟩
private theorem n3_t2272_chunk : Path n3_t2240 32 n3_t2272 :=
  path_of_run (by rfl)
private theorem n3_t2272_path : Path (start 3) 2272 n3_t2272 :=
  n3_t2240_path.join n3_t2272_chunk

private def n3_t2304 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 1, 20, 1, 21, 1, 20, 24, 9, 14, 24, 14, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 23, 3, .east⟩
private theorem n3_t2304_chunk : Path n3_t2272 32 n3_t2304 :=
  path_of_run (by rfl)
private theorem n3_t2304_path : Path (start 3) 2304 n3_t2304 :=
  n3_t2272_path.join n3_t2304_chunk

private def n3_t2336 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 1, 20, 1, 21, 1, 20, 0, 17, 31, 17, 22, 24, 14, 24, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 27, 3, .east⟩
private theorem n3_t2336_chunk : Path n3_t2304 32 n3_t2336 :=
  path_of_run (by rfl)
private theorem n3_t2336_path : Path (start 3) 2336 n3_t2336 :=
  n3_t2304_path.join n3_t2336_chunk

private def n3_t2368 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 1, 20, 1, 21, 1, 20, 0, 17, 7, 17, 31, 17, 14, 0, 23, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 27, 3, .west⟩
private theorem n3_t2368_chunk : Path n3_t2336 32 n3_t2368 :=
  path_of_run (by rfl)
private theorem n3_t2368_path : Path (start 3) 2368 n3_t2368 :=
  n3_t2336_path.join n3_t2368_chunk

private def n3_t2391 : State :=
  ⟨[4, 18, 1, 20, 0, 21, 7, 17, 1, 20, 1, 21, 7, 17, 7, 17, 1, 20, 1, 21, 1, 20, 0, 17, 7, 17, 7, 17, 31, 17, 7, 9, 14, 24, 14, 24, 23, 9, 14, 24, 22, 8], 30, 5, .north⟩
private theorem n3_t2391_chunk : Path n3_t2368 23 n3_t2391 :=
  path_of_run (by rfl)
private theorem n3_t2391_path : Path (start 3) 2391 n3_t2391 :=
  n3_t2368_path.join n3_t2391_chunk

/-- The first exterior pose of the 42-column board, counted in cell updates. -/
theorem first_exit_3 : FirstExitAt (start 3) 2391 30 5 .north :=
  ⟨n3_t2391, n3_t2391_path, rfl, rfl, rfl, rfl⟩

theorem first_exit_small {n : ℕ} (hn : n = 2 ∨ n = 3) :
    FirstExitAt (start n) (time n) (↑(halfWidth n + 2*n + 3)) 5 .north := by
  rcases hn with rfl | rfl
  · exact first_exit_2
  · exact first_exit_3

end FiveRow.Cell
