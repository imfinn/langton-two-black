import Langton.B92Frame

/-! # B92 §4. Simultaneous finite realization

Strict role inequalities eventually give gaps of any prescribed length
on the original calendar. Within a source role, unit steps convert site
separation to date separation. Equal crossing rank then orders the readers.
The signed factors are checked at every date in their finite intervals.
-/

namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m M d l Q : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable {U : Motion} {O s : Fin m → Word} {q : Slots m}

private theorem move_layout {o B : Fin m → Point} (g : Layout m M U o B q)
    (p : Point) (md : d ≤ M) :
    Layout m d U (fun i => o i + p) (fun j => B j + p) q := by
  have shift (j c i) :
      tooth U (fun j => B j + p) q j c i = tooth U B q j c i + p :=
    add_right_comm _ _ _
  have dist (a b : Point) : sep (a+p) (b+p) = sep a b := by
    simp [sep,Prod.fst_add,Prod.snd_add]
  have proj (c) (a : Point) : axis c (a+p) = axis c a + axis c p := by cases c <;> rfl
  refine ⟨?_,?_,?_,?_,?_,g.ordered,g.terminal,g.phase⟩
  · intro i a lt c
    rw [proj,proj,add_sub_add_right_eq_sub]
    exact ⟨md.trans_lt (g.progress i a lt c).1,(g.progress i a lt c).2⟩
  · intro j c i
    rw [shift,proj,g.aligned,proj]
  · intro j c i a
    rw [shift,dist]
    exact md.trans_lt (g.away j c i a)
  · intro j c i b a ne
    rw [shift,shift,dist]
    exact md.trans_lt (g.apart j c i b a ne)
  · rcases g.copies with same|apart
    · left
      intro j k c i
      rw [shift,shift,same j k]
    · right
      intro j k ne c i b a
      rw [shift,shift,dist]
      exact md.trans_lt (apart j k ne c i b a)

private theorem date_dist (B : Recording R k D L) {I J : V} (i : I ∈ B.S) (j : J ∈ B.S) :
    sep I.site J.site ≤ ((I.w:ℤ) - J.w).natAbs ∧
    sep I.site J.site ≤ ((I.r:ℤ) - J.r).natAbs := by
  have walk (a b : ℕ) (e : (run B.c a).pos = I.site) (f : (run B.c b).pos = J.site) :
      sep I.site J.site ≤ ((a:ℤ) - b).natAbs := by
    rw [← e,← f]
    change sup _ _ ≤ _
    rcases le_total a b with ab|ba
    · rw [sup_symm]
      exact (sup_run _ _ _ ab).trans (by omega)
    · exact (sup_run _ _ _ ba).trans (by omega)
  obtain ⟨u,v,a,b,_,_,p,_,r,_⟩ := genuine (B.sound I i) (B.full I i)
  obtain ⟨w,z,c,d,_,_,q,_,s,_⟩ := genuine (B.sound J j) (B.full J j)
  exact ⟨(walk u w p q).trans (by omega),(walk v z r s).trans (by omega)⟩

private theorem equal_rank (B : Recording R k D L) {I J : V} (i : I ∈ B.S) (j : J ∈ B.S)
    (same : B.ρ I = B.ρ J) (dist : M < sep I.site J.site)
    (mr : R ≤ M) (ml : l ≤ M) (before : I.w < J.w) (wait : J.w < I.r) :
    Encloses l I J := by
  have rev : J.r ≤ I.r := le_of_not_gt fun bad =>
    (B.ranked.2 I i J j ⟨before,wait,bad,mr.trans_lt dist⟩).ne same
  obtain ⟨a,b⟩ := date_dist B i j
  unfold Encloses
  omega

namespace Replay
variable (h : Replay A x)

private theorem literal_factor (w : Word) (copy : CopyAt x U w) (l : ℕ)
    (times : Bool → Fin m → ℤ) : ∀ᶠ n in atTop,
    Factor (A (h.n n)).c (A (h.n n)).T l U (pos x w + (h.state n 1).pos)
      ((h.time n w:ℤ)+1) times := by
  unfold Factor
  refine eventually_all.mpr fun b => eventually_all.mpr fun i =>
    eventually_all.mpr fun d => eventually_all.mpr fun a => ?_
  let Z := Icc (times b i - ↑(l*U.P)) (times d a + ↑(l*U.P))
  have test (z : ℤ) : ∀ᶠ n in atTop,
      (h.time n (w*tick^z):ℤ)+1 = (h.time n w:ℤ)+1+z ∧
      (h.state n (w*tick^z)).pos = pos x w + (h.state n 1).pos + U.path z ∧
      ((h.state n (w*tick^z)).dir, read (A (h.n n)).c (h.time n (w*tick^z))) = U.letter z := by
    filter_upwards [h.ztime w z,h.position (w*tick^z),h.direction (w*tick^z),
      h.color (w*tick^z)] with n date site dir color
    rw [site,(copy z).1,add_right_comm (pos x w),dir,color]
    exact ⟨by omega,rfl,(copy z).2⟩
  filter_upwards [(eventually_all_finset Z).mpr fun z _ => test z] with n good
  intro z low high
  exact ⟨_,(h.idx n (w*tick^z)).isLt,good z (mem_Icc.mpr ⟨low,high⟩)⟩

private theorem realized (w : Word) (lt : h.role w < h.role (w*star)) :
    ∀ᶠ n in atTop, h.vert n w ∈ (A (h.n n)).S ∧
      (h.vert n w).site = pos x w + (h.state n 1).pos ∧
      (h.vert n w).w = h.time n w + 1 ∧ (h.vert n w).r = h.time n (w*star) + 1 := by
  filter_upwards [h.at_vertex w,h.position w,h.outgoing w ((h.less _ _).mp lt)] with n a p e
  exact ⟨a.1,a.2.symm.trans p,e⟩

private theorem chronology (W : Finset Word) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ u ∈ W, ∀ v ∈ W, h.role u < h.role v →
      h.time n u + l < h.time n v := by
  refine (eventually_all_finset W).mpr fun u _ => (eventually_all_finset W).mpr fun v _ =>
    eventually_all.mpr fun lt => ?_
  filter_upwards [h.far_time u v ((h.less _ _).mp lt) (l+1)] with n e
  omega

set_option maxHeartbeats 1200000 in
/-- A recurrent frame gives a literal pattern in every sufficiently late
finite replay. The bound l can even be zero. -/
theorem transfer_grid (f : h.Frame M U O s q) (mr : R ≤ M) (md : d ≤ M) (ml : l ≤ M)
    (small : U.P ≤ Q) :
    ∀ᶠ n in atTop, PatternB (A (h.n n)).c (A (h.n n)).T m d l Q (A (h.n n)).S := by
  let t := writer s q
  have tr (j c i) : h.role (t j c i) = h.role (s j) := h.zrole _ _
  have tl (j c i) : h.role (t j c i) < h.role (t j c i*star) :=
    (tr j c i).trans_lt (f.ext j c i)
  let E := univ.image O ∪ univ.image (fun p : Fin m × Bool × Fin m => t p.1 p.2.1 p.2.2)
  let W := E ∪ E.image (· * star)
  have oo (i) : O i ∈ E := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have tt (j c i) : t j c i ∈ E := mem_union_right _ (mem_image_of_mem _ (mem_univ (j,c,i)))
  have start {w} (e : w ∈ E) : w ∈ W := mem_union_left _ e
  have stop {w} (e : w ∈ E) : w*star ∈ W := mem_union_right _ (mem_image_of_mem _ e)
  choose r rank using f.ranks
  have outer := eventually_all.mpr fun i => h.realized _ (f.outer i)
  have teeth := eventually_all.mpr fun j => eventually_all.mpr fun c => eventually_all.mpr fun i =>
    (h.realized _ (tl j c i)).and ((h.ztime (s j) (q j c i)).and (h.rank _ (rank j c i)))
  have factors := eventually_all.mpr fun j => h.literal_factor _ (f.source j) l (q j)
  filter_upwards [outer,teeth,factors,h.chronology W (l+l*U.P)] with n out inn lit order
  let B := A (h.n n)
  let p := (h.state n 1).pos
  let base (j) := pos x (s j) + p
  let date (j) := (h.time n (s j):ℤ)+1
  let I (i) := h.vert n (O i)
  let J (j c i) := h.vert n (t j c i)
  have jm (j c i) : J j c i ∈ B.S := (inn j c i).1.1
  have jp (j c i) : (J j c i).site = tooth U base q j c i := by
    change (h.vert n (writer s q j c i)).site = _
    rw [(inn j c i).1.2.1]
    change pos x (s j*tick^(q j c i)) + p = _
    rw [(f.source j _).1]
    exact add_right_comm _ _ _
  have jd (j c i) : ((J j c i).w:ℤ) = date j + q j c i := by
    have a : (J j c i).w = h.time n (t j c i) + 1 := (inn j c i).1.2.2.1
    have b : (h.time n (t j c i):ℤ) = h.time n (s j) + q j c i := (inn j c i).2.1
    unfold date
    omega
  have wait (j c i b a) : (J j c i).w + (l+l*U.P) < (J j b a).r := by
    have e := order _ (start (tt j c i)) _ (stop (tt j b a)) ((tr j c i).trans_lt (f.ext j b a))
    unfold J
    rw [(inn j c i).1.2.2.1,(inn j b a).1.2.2.2]
    omega
  have opening (a j c i) : (I a).w + (l+l*U.P) < (J j c i).w := by
    have u := order _ (start (oo a)) _ (start (tt j c i))
      ((f.contains a j c i).1.trans_eq (tr j c i).symm)
    unfold I J
    rw [(out a).2.2.1,(inn j c i).1.2.2.1]
    omega
  have previous (j k) (lt : j < k) (c i b a) : (J j c i).r + (l+l*U.P) < (J k b a).w := by
    have u := order _ (stop (tt j c i)) _ (start (tt k b a))
      ((f.blocks j k lt c i).trans_eq (tr k b a).symm)
    unfold J
    rw [(inn j c i).1.2.2.2,(inn k b a).1.2.2.1]
    omega
  have far (j c i b a) (ne : (c,i) ≠ (b,a)) : M < sep (J j c i).site (J j b a).site := by
    rw [jp,jp]
    exact (move_layout f.geometry p le_rfl).apart j c i b a ne
  refine ⟨U,I,J,base,q,date,small,fun i => (out i).1,jm,?_,jp,jd,lit,?_,?_,?_,
    ?_,?_,?_,?_⟩
  · have e : (fun i => (I i).site) = fun i => pos x (O i) + p := funext fun i => (out i).2.1
    rw [e]
    exact move_layout f.geometry p md
  · intro i a lt
    obtain ⟨x,y⟩ := f.chain i a lt
    have u := order _ (start (oo a)) _ (start (oo i)) x
    have v := order _ (stop (oo i)) _ (stop (oo a)) y
    unfold Encloses I
    rw [(out a).2.2.1,(out i).2.2.1,(out a).2.2.2,(out i).2.2.2]
    omega
  · intro a j c i
    have u := opening a j c i
    have v := order _ (stop (tt j c i)) _ (stop (oo a)) (f.contains a j c i).2
    refine ⟨by omega,?_⟩
    unfold I J
    rw [(out a).2.2.2,(inn j c i).1.2.2.2]
    omega
  · intro j k lt c i b a
    have := previous j k lt c i b a
    omega
  · intro j c i b a
    have := wait j c i b a
    omega
  · intro j c i a lt
    apply equal_rank B (jm j c i) (jm j c a)
      ((inn j c i).2.2.trans (inn j c a).2.2.symm)
      (far j c i c a (by simp [lt.ne])) mr ml
    · have x := jd j c i
      have y := jd j c a
      have z := f.geometry.ordered j c c i a lt
      omega
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) (wait j c a c i)
  · intro j c i b a ne
    have lt := ml.trans_lt (far j c i b a ne)
    obtain ⟨x,y⟩ := date_dist B (jm j c i) (jm j b a)
    exact ⟨lt.le.trans x,lt.le.trans y⟩
  · intro j c i
    refine ⟨fun a => ?_,fun b a => ?_,fun k lt b a => ?_⟩
    · have := opening a j c i
      omega
    · have := wait j c i b a
      omega
    · have := previous k j lt b a c i
      omega

end Replay
end
end Langton.F63.B92
