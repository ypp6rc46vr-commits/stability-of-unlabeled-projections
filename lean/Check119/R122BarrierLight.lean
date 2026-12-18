import Check119.R122BarrierArc
import Check119.R122BarrierPlane
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Real

theorem many (z : I → ℂ) (T : Finset I) {N : ℕ} (size : T.card = N) (p : 0 < N)
    {s : ℝ} (e : ∑ i, ‖z i‖^2 ≤ 2*s^2) :
    ∃ B ⊆ T, N < 2*B.card ∧ ∀ i ∈ B, N*‖z i‖^2 ≤ 4*s^2 := by
  classical
  let B := T.filter fun i => N*‖z i‖^2 ≤ 4*s^2
  have sub : B ⊆ T := filter_subset _ _
  refine ⟨B,sub,?_,fun i hi => (mem_filter.mp hi).2⟩
  by_contra! g
  let H := T \ B
  have c : H.card = N-B.card := by rw [show H = _ from rfl,card_sdiff_of_subset sub,size]
  have h : H.Nonempty := card_pos.mp (by omega)
  have gt (i) (hi : i ∈ H) : 4*s^2 < N*‖z i‖^2 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge fun k => b (mem_filter.mpr ⟨a,k⟩)
  have sum := sum_lt_sum_of_nonempty h gt
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  have a := (sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖z i‖^2) (subset_univ H)
    (fun i _ _ => sq_nonneg _)).trans e
  have u : (N:ℝ) ≤ 2*H.card := by exact_mod_cast (by omega : N ≤ 2*H.card)
  linarith [mul_le_mul_of_nonneg_right u (sq_nonneg s),mul_le_mul_of_nonneg_left a (Nat.cast_nonneg N)]

def normal (u v : E) (a : ℝ) := cos a • v - sin a • u
def coord (u v x : E) : ℂ := ⟨⟪x,u⟫,⟪x,v⟫⟩

omit [FiniteDimensional ℝ E] in
theorem unitNormal {u v : E} (a : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (perp : ⟪u,v⟫ = 0) :
    ‖normal u v a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [normal,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,perp]
  simp [norm_smul,hu,hv,sq_abs,cos_sq_add_sin_sq]

omit [FiniteDimensional ℝ E] in
theorem projected (u v x : E) (a : ℝ) :
    ⟪x,normal u v a⟫ = ‖coord u v x‖ * sin ((coord u v x).arg-a) := by
  rw [normal,inner_sub_right,real_inner_smul_right,real_inner_smul_right,sin_sub,mul_sub,
    ← mul_assoc,← mul_assoc,Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg]
  simp [coord,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem clusterBound (u v x : E) (a s : ℝ) (r N : ℕ)
    (small : N*‖coord u v x‖^2 ≤ 4*s^2)
    (arc : N*|sin ((coord u v x).arg-a)| ≤ (r:ℝ)*π) :
    (N:ℝ)^3*⟪x,normal u v a⟫^2 ≤ 4*s^2*r^2*π^2 := by
  have q := mul_le_mul small (pow_le_pow_left₀ (by positivity) arc 2) (sq_nonneg _) (by positivity)
  rw [mul_pow,mul_pow, sq_abs] at q
  rw [projected,mul_pow]
  linarith

end
end R122Barrier
#print axioms R122Barrier.many
#print axioms R122Barrier.unitNormal
#print axioms R122Barrier.projected
#print axioms R122Barrier.clusterBound
