import Langton.K4First

/-!
# Long endpoints and their external witnesses

Every bounded forward window contains a long endpoint once the window is
large enough. A long endpoint itself is external, or its version encloses
an external extreme endpoint reached by a clipped launch. We retain a cut
at which the original version is live, indexed by this external endpoint.
-/

namespace Langton.F63.B92
open Filter Finset
open scoped Classical

def clipRadius (R : ℕ) := max R (raceClock R 4 R)
def longLimit (R : ℕ) := max (clipRadius R) (raceClock R 4 (clipRadius R))

namespace Replay

variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)

def LongAt (w : Word) (H : ℕ) := ∀ᶠ i in atTop,
  (h.vert i w).w + H < (h.vert i w).r

noncomputable def cutAt (i : ℕ) (w : Word) := h.time i w + (if x (w,.black) then 0 else 1)

include h

theorem color_end (w : Word) : ∀ᶠ i in atTop,
    (x (w,.black) = false → (h.vert i w).w = h.time i w + 1) ∧
    (x (w,.black) = true → (h.vert i w).r = h.time i w + 1) := by
  filter_upwards [h.color w,h.endpoints w,h.at_vertex w] with i c e atv
  have p := atCall ((A (h.n i)).sound _ atv.1) (h.idx i w).isLt
    (show EndAt (h.vert i w) (h.time i w) by unfold EndAt;omega)
  rw [← c]
  exact p.2

theorem live_cutAt (w : Word) : ∀ᶠ i in atTop, Live (h.vert i w) (h.cutAt i w) := by
  filter_upwards [h.at_vertex w,h.color_end w] with i a c
  have := ((A (h.n i)).sound _ a.1).order
  unfold Live cutAt
  cases b : x (w,.black) <;> simp [b] at c ⊢ <;> omega

theorem external_long (w : Word) (ext : h.role w ≠ h.role (w*star)) (H : ℕ) : h.LongAt w H := by
  rcases lt_or_gt_of_ne ext with lt|lt
  · have p := (h.less _ _).mp lt
    filter_upwards [h.outgoing w p,h.far_time _ _ p (H+1)] with i a b
    omega
  · have p := (h.less _ _).mp lt
    filter_upwards [h.incoming w p,h.far_time _ _ p (H+1)] with i a b
    omega

theorem short_unless_long (w : Word) (H : ℕ) (no : ¬h.LongAt w H) :
    ∀ᶠ i in atTop, ShortCall (A (h.n i)).c H (h.time i w) := by
  have same : h.role w = h.role (w*star) := by
    by_contra ne
    exact no (h.external_long w ne H)
  obtain ⟨z,e⟩ := (h.same_iff _ _).mp ((h.same _ _).mp same)
  have bound : z.natAbs ≤ H := by
    by_contra! big
    apply no
    filter_upwards [e,h.endpoints w,h.at_vertex w] with i d a v
    have := ((A (h.n i)).sound _ v.1).order
    omega
  filter_upwards [e,h.endpoints w,h.at_vertex w,h.partner_site w,h.color_end w,h.color w]
    with i d a v ps col c
  have := ((A (h.n i)).sound _ v.1).order
  constructor <;> intro b <;> rw [c] at b
  · have := col.1 b
    exact ⟨h.time i (w*star),by omega,by omega,ps⟩
  · have := col.2 b
    exact ⟨h.time i (w*star),by omega,by omega,ps⟩

theorem nearby_long (w : Word) (H : ℕ) :
    ∃ n ∈ range (shortLimit H + 1), h.LongAt (w*tick^n) H := by
  by_contra! no
  obtain ⟨i,all⟩ := ((eventually_all_finset (range (shortLimit H + 1))).mpr
    fun n m => (h.ztime w (n:ℤ)).and (h.short_unless_long _ H (no n m))).exists
  have len := short_run (A (h.n i)).c (h.time i w) (h.time i w + (shortLimit H+1)) H
    (by omega) (by
      intro t l u
      obtain ⟨eq,ok⟩ := all (t-h.time i w) (mem_range.mpr (by omega))
      rw [zpow_natCast] at eq
      rw [show t = h.time i (w*tick^(t-h.time i w)) by omega]
      exact ok)
  omega

private def Payment (i : ℕ) (w v : Word) :=
  (h.vert i w).w ≤ h.time i v ∧ h.time i v + 1 < (h.vert i w).r ∧
  ((A (h.n i)).ρ (h.vert i v) = 0 ∨ (A (h.n i)).ρ (h.vert i v) = 3) ∧
  (h.vert i v).w + clipRadius R < (h.vert i v).r ∧
  Landing R (clipRadius R) (pos x v - pos x w)

private theorem internal_payment (w : Word) (lng : h.LongAt w (longLimit R))
    (same : h.role w = h.role (w*star)) :
    ∃ v, h.role v = h.role w ∧ ∃ᶠ i in atTop, h.Payment i w v := by
  obtain ⟨z,e⟩ := (h.same_iff _ _).mp ((h.same _ _).mp same)
  obtain ⟨j,_,rank⟩ := h.rank_exists w
  have mid : j = 1 ∨ j = 2 := by
    by_contra! out
    obtain ⟨d,b,t⟩ := h.extreme_internal w same rank out.1 out.2
    obtain ⟨i,u,l,a⟩ := (t.and (lng.and (h.endpoints w))).exists
    change d.natAbs ≤ clipRadius R at b
    unfold longLimit at l
    omega
  by_contra! no
  let M := z.natAbs
  have avoid (d : ℤ) : ∀ᶠ i in atTop,
      (h.time i (w*tick^d) : ℤ) = h.time i w + d ∧
      (h.vert i (w*tick^d)).site - (h.vert i w).site = pos x (w*tick^d) - pos x w ∧
      ¬ h.Payment i w (w*tick^d) := by
    refine (h.ztime w d).and ((h.site_diff _ _).and ?_)
    exact not_frequently.mp (no _ (h.zrole w d))
  obtain ⟨i,avoid,eq,ends,l,atv,rk,cov⟩ := (((eventually_all_finset
    (Icc (-(M:ℤ)) (M:ℤ))).mpr (fun d _ => avoid d)).and
      (e.and ((h.endpoints w).and (lng.and ((h.at_vertex w).and ((h.rank w rank).and
        (h.internal_covered w same))))))).exists
  have large : (h.vert i w).w + raceClock R 4 (clipRadius R) < (h.vert i w).r := by
    unfold longLimit at l
    omega
  obtain ⟨J,m,ext,big,land,t,left,right,atJ⟩ := (A (h.n i)).middle_payment atv.1
    (by rw [rk];exact mid) cov (le_max_left _ _) large
  let d := (t:ℤ) - h.time i w
  obtain ⟨date,site,bad⟩ := avoid d (mem_Icc.mpr (by unfold d M;omega))
  have t_eq : t = h.time i (w*tick^d) := by have : d = (t:ℤ) - h.time i w := rfl;omega
  rw [t_eq] at atJ left right
  have j_eq : h.vert i (w*tick^d) = J := (A (h.n i)).unique m atJ
  rw [j_eq] at site
  rw [site] at land
  apply bad
  unfold Payment
  rw [j_eq]
  exact ⟨left,right,ext,big,land⟩

/-- Charge a long call to an external call on the same role. For an
internal version the charge is to a genuine extreme handoff, strictly
inside the version, at a displacement supplied by the clipped launch. -/
theorem external_witness (w : Word) (lng : h.LongAt w (longLimit R)) :
    ∃ v, h.role v = h.role w ∧ h.role v ≠ h.role (v*star) ∧
      (v = w ∨ (Landing R (clipRadius R) (pos x v - pos x w) ∧
        ∃ j, x (v,.rank j) = true ∧ (j = 0 ∨ j = 3))) ∧
      ∀ᶠ i in atTop, Live (h.vert i w) (h.cutAt i v) := by
  by_cases same : h.role w = h.role (w*star)
  case neg => exact ⟨w,rfl,same,.inl rfl,h.live_cutAt w⟩
  obtain ⟨v,role,pay⟩ := h.internal_payment w lng same
  obtain ⟨j,_,rk⟩ := h.rank_exists v
  obtain ⟨i,p,eq⟩ := (pay.and_eventually (h.rank v rk)).exists
  have out : j = 0 ∨ j = 3 := by rw [← eq];exact p.2.2.1
  refine ⟨v,role,?_,.inr ⟨p.2.2.2.2,j,rk,out⟩,?_⟩
  · intro internal
    obtain ⟨z,b,e⟩ := h.extreme_internal v internal rk (by omega) (by omega)
    obtain ⟨i,pay,shift,ends⟩ := (pay.and_eventually (e.and (h.endpoints v))).exists
    have := pay.2.2.2.1
    change z.natAbs ≤ clipRadius R at b
    omega
  · obtain ⟨z,e⟩ := (h.same_iff _ _).mp ((h.same _ _).mp same)
    obtain ⟨d,f⟩ := (h.same_iff _ _).mp ((h.same _ _).mp role.symm)
    have good := e.and (f.and ((h.endpoints w).and (h.at_vertex w)))
    obtain ⟨k,q,eq₁,eq₂,ends,atv⟩ := (pay.and_eventually good).exists
    have lo := q.1
    have hi := q.2.1
    filter_upwards [good] with l o
    have order := ((A (h.n l)).sound _ o.2.2.2.1).order
    obtain ⟨_,_,e,_⟩ := o
    unfold Live cutAt
    split <;> omega

end Replay
end Langton.F63.B92
