import Check119.R122BarrierEnergy
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped InnerProductSpace
open Submodule
def cut (K : Submodule ℝ E) (A : I → E) (j : I) := K.orthogonalProjection (A j)

theorem dropBound {A : I → E} {i : I} (nz : A i ≠ 0) {s : ℝ}
    (small : energy A ≤ (finrank ℝ E:ℝ) * s^2)
    (p : ‖A i‖^2 * energy A ≤ (finrank ℝ E:ℝ) * ∑ j, ⟪A i,A j⟫^2) :
    energy (cut (ℝ ∙ A i)ᗮ A) ≤ (finrank ℝ E - 1 : ℝ) * s^2 := by
  let K := ℝ ∙ A i
  let d := (finrank ℝ E:ℝ)
  have t := K.finrank_add_finrank_orthogonal
  have z : finrank ℝ K = 1 := finrank_span_singleton nz
  have pos : 1 ≤ d := by unfold d;exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
  have b (j) : ⟪A i,A j⟫^2 ≤ ‖A i‖^2 * ‖cut K A j‖^2 := by
    let u : K := ⟨A i, Submodule.mem_span_singleton_self _⟩
    have h := abs_real_inner_le_norm u (cut K A j)
    rw [cut,inner_orthogonalProjection_eq_of_mem_left] at h
    exact (sq_abs _).symm.trans_le (((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h).trans_eq (mul_pow _ _ _))
  have c : energy A ≤ d * energy (cut K A) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz))
    apply p.trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum (s:=univ) (fun j _ => b j)).trans_eq (mul_sum _ _ _).symm)
      (by positivity)
  have q : energy A = energy (cut K A) + energy (cut Kᗮ A) := by
    unfold energy
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => norm_sq_eq_add_norm_sq_projection (A j) K
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le pos)
  change d * energy (cut Kᗮ A) ≤ d*((d-1)*s^2)
  change energy A ≤ d*s^2 at small
  nlinarith [congrArg (d * ·) q,mul_le_mul_of_nonneg_left small (sub_nonneg.mpr pos)]

theorem chooseCut (S : Finset I) (A : I → E) (nonempty : S.Nonempty)
    (dim : 1 ≤ finrank ℝ E) {s : ℝ} (small : energy A ≤ (finrank ℝ E:ℝ) * s^2)
    (z : ∀ i ∉ S, A i = 0) :
    ∃ (K : Submodule ℝ E) (i : I), i ∈ S ∧ finrank ℝ K + 1 = finrank ℝ E ∧
      cut K A i = 0 ∧ energy (cut K A) ≤ (finrank ℝ E - 1 : ℝ)*s^2 := by
  classical
  by_cases n : ∃ i, A i ≠ 0
  · obtain ⟨i,nz,p⟩ := pivot A n
    refine ⟨(ℝ ∙ A i)ᗮ,i,by_contra (fun h => nz (z i h)),?_,
      orthogonalProjection_orthogonalComplement_singleton_eq_zero _,dropBound nz small p⟩
    have t := (ℝ ∙ A i).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton nz,add_comm] at t
    exact t
  push Not at n
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨u,hu⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank ℝ E from dim)
  refine ⟨(ℝ ∙ u)ᗮ,i,hi,?_,by simp [cut,n],?_⟩
  · have t := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu,add_comm] at t
    exact t
  have he : 0 ≤ (finrank ℝ E - 1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast dim)
  simpa [energy,cut,n] using mul_nonneg he (sq_nonneg s)

end
end R122Barrier
#print axioms R122Barrier.dropBound
#print axioms R122Barrier.chooseCut
