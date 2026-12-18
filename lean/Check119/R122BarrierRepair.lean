import Check119.R122BarrierBound
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Real
variable {u x : E}

def eraseAxis (u x : E) := x - ⟪x,u⟫ • u

omit [FiniteDimensional ℝ E] in
theorem eraseOrthogonal (p : ‖u‖ = 1) (x : E) :
    ⟪eraseAxis u x,u⟫ = 0 ∧ ‖x - eraseAxis u x‖^2 = ⟪x,u⟫^2 := by
  simp [eraseAxis,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,p,norm_smul]

omit [FiniteDimensional ℝ E] in
theorem nearby (dim : 2 ≤ finrank ℝ E) (p : ‖u‖ = 1) (a : ‖x‖ = 1) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪y,u⟫ = 0 ∧ ‖x-y‖^2 ≤ 2 * ⟪x,u⟫^2 := by
  let z := eraseAxis u x
  have o : ⟪z,u⟫ = 0 := (eraseOrthogonal p x).1
  have e : ‖z‖^2 = 1 - ⟪x,u⟫^2 := by
    rw [show z = eraseAxis u x from rfl,eraseAxis,norm_sub_sq_real,a,norm_smul,p,real_inner_smul_right]
    simp only [Real.norm_eq_abs,mul_one,sq_abs]
    ring
  by_cases q : z = 0
  · obtain ⟨y,h,n⟩ := vanish (fun _ : Unit => u) univ (by simpa using dim)
    have k := n () (mem_univ ())
    have eq : x = ⟪x,u⟫ • u := sub_eq_zero.mp q
    have ort : ⟪x,y⟫ = 0 := by rw [eq,real_inner_smul_left,k,mul_zero]
    refine ⟨y,h,(real_inner_comm _ _).trans k,?_⟩
    rw [q,norm_zero] at e
    rw [norm_sub_sq_real,a,h,ort]
    linarith
  have pos := norm_pos_iff.mpr q
  have l : ⟪x,z⟫ = ‖z‖^2 := by
    rw [e,show z = eraseAxis u x from rfl,eraseAxis,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,a]
    ring
  have k : ‖‖z‖⁻¹ • z‖ = 1 := by simp [norm_smul,q]
  have m : ⟪x,‖z‖⁻¹ • z⟫ = ‖z‖ := by
    rw [real_inner_smul_right,l,sq,← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  refine ⟨_,k,by rw [real_inner_smul_left,o,mul_zero],?_⟩
  rw [norm_sub_sq_real,k,m,a]
  have le : ‖z‖ ≤ 1 := by nlinarith [sq_nonneg ⟪x,u⟫]
  nlinarith

end
end R122Barrier
#print axioms R122Barrier.eraseOrthogonal
#print axioms R122Barrier.nearby
