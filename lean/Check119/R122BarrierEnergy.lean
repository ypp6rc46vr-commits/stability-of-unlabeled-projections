import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def energy (A : I → E) := ∑ i, ‖A i‖^2

theorem parseval (A : I → E) :
    (∑ k, ∑ i, ⟪A i, stdOrthonormalBasis ℝ E k⟫^2) = energy A := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (stdOrthonormalBasis ℝ E).sum_sq_inner_left (A i)

theorem trace (A : I → E) :
    energy A ^ 2 ≤ (finrank ℝ E:ℝ) * ∑ i, ∑ j, ⟪A i,A j⟫^2 := by
  let b := stdOrthonormalBasis ℝ E
  let L := fun k => ∑ i, ⟪A i,b k⟫ • A i
  let t := fun k => ∑ i, ⟪A i,b k⟫^2
  have d (k) : t k ^2 ≤ ‖L k‖^2 := by
    have e : ⟪L k,b k⟫ = t k := by simp [L,t,sum_inner,real_inner_smul_left,pow_two]
    have h := abs_real_inner_le_norm (L k) (b k)
    rw [e,b.orthonormal.1 k,mul_one] at h
    exact (sq_abs _).symm.trans_le (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr h)
  have eq (k) : ‖L k‖^2 =
      ∑ i, ∑ j, ⟪A i,A j⟫ * (⟪A i,b k⟫ * ⟪b k,A j⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold L
    rw [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (A j) (b k)]
    ring
  have e : ∑ k, ‖L k‖^2 = ∑ i, ∑ j, ⟪A i,A j⟫^2 := by
    simp_rw [eq]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← mul_sum,b.sum_inner_mul_inner,pow_two]
  have q := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) t
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at q
  rw [← parseval]
  exact q.trans (mul_le_mul_of_nonneg_left ((sum_le_sum (fun i _ => d i)).trans_eq e) (by positivity))

theorem pivot (A : I → E) (nonzero : ∃ i, A i ≠ 0) :
    ∃ i, A i ≠ 0 ∧ ‖A i‖^2 * energy A ≤ (finrank ℝ E:ℝ) * ∑ j, ⟪A i,A j⟫^2 := by
  classical
  by_contra! h
  let D := fun i => (finrank ℝ E:ℝ) * ∑ j, ⟪A i,A j⟫^2
  have weak (i) : D i ≤ ‖A i‖^2 * energy A := by
    by_cases k : A i = 0
    · simp [D,k]
    exact (h i k).le
  obtain ⟨j,nz⟩ := nonzero
  have a := sum_lt_sum (s:=univ) (fun i _ => weak i) ⟨j,mem_univ _,h j nz⟩
  unfold D at a
  rw [← mul_sum,← sum_mul] at a
  exact (trace A).not_gt (by simpa [pow_two,energy] using a)

end
end R122Barrier
#print axioms R122Barrier.parseval
#print axioms R122Barrier.trace
#print axioms R122Barrier.pivot
