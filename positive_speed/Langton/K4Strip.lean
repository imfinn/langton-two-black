import Langton.K4Bands
import Langton.K4Inverse
import Langton.K4Traffic
import Langton.K4Width
import Langton.K4Sample

/-! # The simultaneous restriction forces bounded transverse widths -/
namespace Langton.F63.B92.Replay
open K4 Finset Filter
variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)

theorem transverse [LocallyFiniteOrder h.Role] (pr : h.Priority)
    (esc : Escapes x) (joint : Returns x) :
    ∃ (v : Point) (W : ℕ), 0 < v.1 ∧ v.2 ≠ 0 ∧
      ∀ u w, h.role u = h.role w → (normal v (pos x u) - normal v (pos x w)).natAbs ≤ W := by
  obtain ⟨v,vx,vy,axis⟩ := h.common_normal pr esc joint
  obtain ⟨bands,nb,ext⟩ := h.extreme_bands pr esc (fun w no => h.inverse_period w no) axis
  let W := slopeSize v * Q R 4
  obtain ⟨C,M,bound⟩ := deep_traffic (normal v) W R
  have traffic := bound h bands nb ext
  let R' := max R (raceClock R 4 R)
  obtain ⟨n,price⟩ := broken_bound R' 0 (cap R 4 2 D L)
  have short (w : Word) (deep : ∀ b ∈ bands (h.role w),
      max C W < (normal v (pos x w) - b).natAbs) (j : ℕ) (rk : x (w,.rank j) = true) :
      j = 1 ∨ j = 2 ∨ ∃ z : ℤ, z.natAbs ≤ R' ∧
        ∀ᶠ i in atTop, (h.time i (w*star) : ℤ) = h.time i w + z := by
    by_cases lo : j = 1
    · exact .inl lo
    by_cases hi : j = 2
    · exact .inr (.inl hi)
    refine .inr (.inr (h.extreme_internal w ?_ rk lo hi))
    by_contra e
    have lt : j < 4 := by
      obtain ⟨i,a,b⟩ := ((h.rank w rk).and (h.at_vertex w)).exists
      rw [← a]
      exact (A (h.n i)).ranked.1 _ b.1
    obtain ⟨b,hb,dist⟩ := ext w e j rk (by omega)
    exact (not_le.mpr (deep b hb)) (dist.trans (le_max_right _ _))
  rcases h.width_or_crop pr (normal v) bands (slopeSize v) (max C W) 2 M n R'
      (normal_lip v) nb (fun a z deep =>
        traffic a z fun b hb => (le_max_left _ _).trans_lt (deep b hb)) short with
    small | ⟨O,I,sub,sep,closed,ok,cheap⟩
  · exact ⟨v,_,vx,vy,small⟩
  obtain ⟨B,s,sub',cover,count,cost⟩ := h.restrict_two (le_max_left _ _) O I sub sep closed ok
  have upper := (price B s sub' cover).trans (Nat.mul_le_mul_left n (Nat.add_le_add_right cost 1))
  exact ((not_le.mpr cheap) (count ▸ upper)).elim
end Langton.F63.B92.Replay
