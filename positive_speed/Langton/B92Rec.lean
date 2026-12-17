import Langton.B92Base

/-! # B92. Joint recurrence of finitely many marked contacts

A word from the root names another call. Mark its exact displacement
and the signed number of roles between it and the root, allowing the
same role as a separate mark. This countable test needs no measurable
choice of roles. In a locally finite replay the marks identify actual
roles. Applying them also to the mates retains both ends of each contact.
-/

namespace Langton.F63.B92
open MeasureTheory Filter Finset B91.Calendar

namespace Joint

abbrev Side := Option (Bool × ℕ)
abbrev Key := Word × Point × Side

def Between (x : Film) (u v : Word) (m : ℕ) :=
  Far x u v ∧ Span x u v m ∧ ¬ Span x u v (m+1)

def Route (x : Film) (u v : Word) : Side → Prop
  | none => Same x u v
  | some (false,m) => Between x u v m
  | some (true,m) => Between x v u m

def Mark (x : Film) (w : Word) (a : Key) :=
  x (w,.atSite a.1 a.2.1) = true ∧ Route x w (w*a.1) a.2.2

def Packet (x : Film) (w : Word) (S : Finset Key) := ∀ a ∈ S, Mark x w a

theorem recenter (x : Film) (w : Word) (S : Finset Key) :
    Packet (rebase w x) 1 S ↔ Packet x w S := by
  apply forall_congr'
  rintro ⟨u,p,_|⟨b,m⟩⟩
  · simp [Mark,Route,same,rebase]
  · cases b <;> simp [Mark,Route,Between,far,span,rebase]

theorem measurable (S : Finset Key) : MeasurableSet {x : Film | Packet x 1 S} := by
  have bm (u v : Word) (m : ℕ) : MeasurableSet {x : Film | Between x u v m} :=
    (far_meas u v).inter ((span_meas u v m).inter (span_meas u v (m+1)).compl)
  unfold Packet
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro a
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro _
  apply (bit_meas 1 (.atSite a.1 a.2.1)).inter
  change MeasurableSet {x : Film | Route x 1 (1*a.1) a.2.2}
  rcases a with ⟨u,p,_|⟨b,m⟩⟩
  · exact (far_meas _ _).compl.inter (far_meas _ _).compl
  · cases b <;> exact bm _ _ m

end Joint
open Joint

def Returns (x : Film) :=
  ∀ w S, Packet x w S → ∀ N : ℕ,
    (∃ i : ℕ, N ≤ i ∧ Packet x (w*tick^i) S) ∧
    (∃ i : ℕ, N ≤ i ∧ Packet x (w*(tick^i)⁻¹) S)

theorem ae_returns {μ : Measure Film} [IsFiniteMeasure μ]
    (pres : ∀ w, MeasurePreserving (shift w) μ μ) : ∀ᵐ x ∂μ, Returns x := by
  unfold Returns
  apply ae_all_iff.mpr
  intro w
  apply ae_all_iff.mpr
  intro S
  have mh := (Joint.measurable S).nullMeasurableSet (μ:=μ)
  have fw := (pres tick).conservative.ae_mem_imp_frequently_image_mem mh
  have bw := (MeasurePreserving.symm _ (pres tick)).conservative.ae_mem_imp_frequently_image_mem mh
  filter_upwards [(pres w).quasiMeasurePreserving.ae (fw.and bw)] with x h
  intro start N
  have hit := (Joint.recenter x w S).mpr start
  obtain ⟨i,li,yes⟩ := frequently_atTop.mp (h.1 hit) N
  obtain ⟨r,lr,ok⟩ := frequently_atTop.mp (h.2 hit) N
  refine ⟨⟨i,li,(Joint.recenter x _ S).mp ?_⟩,⟨r,lr,(Joint.recenter x _ S).mp ?_⟩⟩
  · rw [← future]
    exact yes
  · rw [← past]
    exact ok

namespace Replay
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
variable (h : Replay A x) [LocallyFiniteOrder h.Role]

/-- The partners of both the root and the selected calls retain their
actual roles. The selected calls all move by the same lattice vector. -/
def Copies (w v : Word) (S : Finset Word) :=
  h.role (v*star) = h.role (w*star) ∧
  ∀ u ∈ S, ∃ z : Word, h.role z = h.role u ∧ h.role (z*star) = h.role (u*star) ∧
    pos x z - pos x v = pos x u - pos x w

include h

private theorem exists_route (w u : Word) : ∃ s, Route x w u s := by
  rcases lt_trichotomy (h.role w) (h.role u) with l|e|r
  · refine ⟨some (false,(Ioo (h.role w) (h.role u)).card),?_⟩
    simp [Route,Between,h.span_count,(h.less _ _).mp l]
  · exact ⟨none,(h.same _ _).mp e⟩
  · refine ⟨some (true,(Ioo (h.role u) (h.role w)).card),?_⟩
    simp [Route,Between,h.span_count,(h.less _ _).mp r]

private theorem route_role {w v u z : Word} {s : Side} (e : h.role v = h.role w)
    (a : Route x w u s) (b : Route x v z s) : h.role z = h.role u := by
  have right {r t p : h.Role} (rt : r < t) (tp : t < p) :
      (Ioo r t).card < (Ioo r p).card :=
    card_lt_card ⟨fun i hi => mem_Ioo.mpr
      ⟨(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2.trans tp⟩,
      fun sub => lt_irrefl t (mem_Ioo.mp (sub (mem_Ioo.mpr ⟨rt,tp⟩))).2⟩
  have left {r t p : h.Role} (rt : r < t) (tp : t < p) :
      (Ioo t p).card < (Ioo r p).card :=
    card_lt_card ⟨fun i hi => mem_Ioo.mpr
      ⟨rt.trans (mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2⟩,
      fun sub => lt_irrefl t (mem_Ioo.mp (sub (mem_Ioo.mpr ⟨rt,tp⟩))).1⟩
  rcases s with _|⟨_|_,m⟩
  · exact ((h.same _ _).mpr b).symm.trans (e.trans ((h.same _ _).mpr a))
  · simp only [Route,Between,h.span_count,←h.less,e] at a b
    rcases lt_trichotomy (h.role z) (h.role u) with lt|eq|gt
    · have := right b.1 lt
      omega
    · exact eq
    · have := right a.1 gt
      omega
  · simp only [Route,Between,h.span_count,←h.less,e] at a b
    rcases lt_trichotomy (h.role z) (h.role u) with lt|eq|gt
    · have := left lt a.1
      omega
    · exact eq
    · have := left gt b.1
      omega

omit [LocallyFiniteOrder h.Role] in
private theorem site_bit (w u : Word) (p : Point) :
    x (w,.atSite u p) = true ↔ pos x (w*u) - pos x w = p := by
  obtain ⟨i,a,b⟩ := ((h.position' w u).and (h.query w u p)).exists
  simpa only [a,h.recenter,rebase,mul_one] using b

private theorem packet_for (w : Word) (S : Finset Word) :
    ∃ F, Packet x w F ∧ ∀ v, h.role v = h.role w → Packet x v F → h.Copies w v S := by
  classical
  let E := insert star (S.image (fun u => w⁻¹*u) ∪ S.image (fun u => w⁻¹*u*star))
  choose s route using fun u => h.exists_route w (w*u)
  let key (u : Word) : Key := (u,pos x (w*u) - pos x w,s u)
  refine ⟨E.image key,?_,?_⟩
  · intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact ⟨(h.site_bit _ _ _).mpr rfl,route u⟩
  intro v e b
  have keep (u : Word) (m : u ∈ E) :
      h.role (v*u) = h.role (w*u) ∧ pos x (v*u) - pos x v = pos x (w*u) - pos x w := by
    have k := b _ (mem_image_of_mem key m)
    exact ⟨h.route_role e (route u) k.2,(h.site_bit _ _ _).mp k.1⟩
  refine ⟨(keep star (mem_insert_self _ _)).1,?_⟩
  intro u hu
  have b₁ := keep (w⁻¹*u) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hu)))
  have b₂ := keep (w⁻¹*u*star) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hu)))
  refine ⟨v*(w⁻¹*u),?_⟩
  simp only [mul_inv_cancel_left] at b₁
  simp only [← mul_assoc,mul_inv_cancel,one_mul] at b₂
  exact ⟨b₁.1,by simpa only [← mul_assoc] using b₂.1,b₁.2⟩

/-- Simultaneous returns of an arbitrary finite collection of actual contacts,
arbitrarily late and early in one fixed role. -/
theorem repeat_sites (recurs : Returns x) (w : Word) (S : Finset Word) (N : ℕ) :
    (∃ i : ℕ, N ≤ i ∧ h.Copies w (w*tick^i) S) ∧
    (∃ i : ℕ, N ≤ i ∧ h.Copies w (w*(tick^i)⁻¹) S) := by
  obtain ⟨F,start,copy⟩ := h.packet_for w S
  obtain ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩ := recurs w F start N
  exact ⟨⟨i,hi,copy _ (h.nrole w i) a⟩,⟨j,hj,copy _ (h.prole w j) b⟩⟩

end Replay
end Langton.F63.B92
