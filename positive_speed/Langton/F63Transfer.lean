import Langton.F63Clock
import Langton.F63Graph

/-! # F63 §2. Transport completed paths under clipping and time reversal

Reversal changes every signed read to its complement, interchanges each
genuine pair's endpoints and reverses the ordering of arrows. Only pairs
strictly internal to the observed calls are needed.
-/

namespace Langton.F63

def Free (c : State) (n R k : ℕ) := ¬ ∃ f, CompletedPath c n R k f

theorem free_mono {c : State} {n m R k : ℕ} (le : m ≤ n) (h : Free c n R k) :
    Free c m R k := by
  rintro ⟨f,hf,arrows⟩
  apply h
  refine ⟨f,?_,arrows⟩
  intro i hi
  obtain ⟨w,r,a,b,lt,lim,rest⟩ := hf i hi
  exact ⟨w,r,a,b,lt,lim.trans_le le,rest⟩

/-- Undo the spatial translation of a matched prefix. -/
private def shiftSite (x : Point) (I : V) : V := ⟨I.site + x,I.w,I.r⟩

private theorem shift_arrow (x : Point) {R : ℕ} {I J : V} (h : Arrow R I J) :
    Arrow R (shiftSite x I) (shiftSite x J) := by
  simpa only [Arrow,shiftSite,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using h

theorem free_clip (c d : State) (n R k : ℕ) (p : Prefix c d n) (h : Free c n R k) :
    Free d n R k := by
  rintro ⟨f,hf,arrows⟩
  apply h
  let x := c.pos - d.pos
  have site (i : ℕ) (hi : i < n) (q : Point) :
      (run c i).pos = q+x ↔ (run d i).pos = q := by
    have e := (p.1 i hi.le).1
    unfold relPos at e
    have eq : (run c i).pos = (run d i).pos + x := by
      rw [sub_eq_iff_eq_add.mp e]
      unfold x
      abel
    rw [eq,add_left_inj]
  refine ⟨fun i => shiftSite x (f i),?_,fun i hi => shift_arrow _ (arrows i hi)⟩
  intro i hi
  obtain ⟨w,r,a,b,lt,lim,pw,ww,pr,br,gap⟩ := hf i hi
  refine ⟨w,r,a,b,lt,lim,(site w (lt.trans lim) _).mpr pw,
    (p.2 w (lt.trans lim)).trans ww,(site r lim _).mpr pr,(p.2 r lim).trans br,?_⟩
  exact fun j hj lj eq => gap j hj lj ((site j (lj.trans lim) _).mp eq)

/-- Reverse call i undoes the original call n-i, which is call n-1-i
in the orbit restarted at step c. The two colors are opposite. -/
theorem reverse_call (c : State) (n i : ℕ) (hi : i < n) :
    let u := inverse (run c (n+1))
    (run u i).pos = (run (step c) (n-1-i)).pos ∧
    read u i = !(read (step c) (n-1-i)) := by
  have eq : run (step c) (n-1-i) = run c (n-i) := by
    change run (run c 1) (n-1-i) = _
    rw [← run_add, show 1+(n-1-i) = n-i by omega]
  dsimp only [read]
  rw [eq,inverse_run _ _ _ hi.le,run,inverse_pos]
  simp [inverse,step]

private def reflect (n : ℕ) (I : V) : V := ⟨I.site,n+1-I.r,n+1-I.w⟩

private theorem reflect_genuine (c : State) (n : ℕ) (I : V)
    (g : Genuine (inverse (run c (n+1))) n I) :
    Genuine (step c) n (reflect n I) := by
  obtain ⟨w,r,a,b,lt,lim,pw,ww,pr,br,gap⟩ := g
  obtain ⟨rwpos,rwcol⟩ := reverse_call c n w (lt.trans lim)
  obtain ⟨rrpos,rrcol⟩ := reverse_call c n r lim
  rw [rwcol] at ww
  rw [rrcol] at br
  refine ⟨n-1-r,n-1-w,?_,?_,by omega,by omega,rrpos.symm.trans pr,
    by simpa using br,rwpos.symm.trans pw,by simpa using ww,?_⟩
  · dsimp [reflect]; omega
  · dsimp [reflect]; omega
  · intro j hj lj eq
    apply gap (n-1-j) (by omega) (by omega)
    rw [(reverse_call c n (n-1-j) (by omega)).1,show n-1-(n-1-j) = j by omega]
    exact eq

private theorem reflect_arrow {c : State} {n R : ℕ} {I J : V} (g : Genuine c n J)
    (h : Arrow R I J) : Arrow R (reflect n J) (reflect n I) := by
  obtain ⟨w,r,a,b,lt,lim,_⟩ := g
  obtain ⟨x,y,z,d⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [reflect]; omega
  · dsimp [reflect]; omega
  · dsimp [reflect]; omega
  · change R < sup J.site I.site
    rw [sup_symm]
    exact d

theorem free_reverse (c : State) (n R k : ℕ) (h : Free (step c) n R k) :
    Free (inverse (run c (n+1))) n R k := by
  rintro ⟨f,hf,arrows⟩
  apply h
  refine ⟨fun i => reflect n (f (k-i)),fun i _ => reflect_genuine _ _ _ (hf _ (by omega)),?_⟩
  intro i hi
  have a := arrows (k-(i+1)) (by omega)
  rw [show k-(i+1)+1 = k-i by omega] at a
  exact reflect_arrow (hf (k-i) (by omega)) a

end Langton.F63
