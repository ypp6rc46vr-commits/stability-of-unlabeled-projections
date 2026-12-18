import Check119.CS122Signed
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

def energy (f : I → ℝ) := ∑ i, f i ^ 2
def wedge (f g : I → ℝ) := ∑ i, min (f i ^ 2) (g i ^ 2)
def present (A : I → E) (f : I → ℝ) := ∃ p : E, ∀ i, ⟪A i,p⟫ = f i

theorem exactRows (ab : a ≠ b) (p q : E) (A : I → E) :
    let X := cloud a b (p+q)
    let Y := cloud a b (p-q)
    let r := 8 * wedge (fun i => ⟪A i,p⟫) (fun i => ⟪A i,q⟫)
    (∀ σ, r ≤ output A X Y σ) ∧ (∃ σ, r = output A X Y σ) := by
  dsimp only [wedge,output]
  rw [mul_sum]
  constructor
  · intro σ
    refine sum_le_sum fun i _ => ?_
    have e (x : E) (j) : cloud a b ⟪A i,x⟫ j = ⟪A i,cloud a b x j⟫ := by
      unfold cloud;split_ifs <;> simp [inner_neg_right]
    have h := lowerPair ab ⟪A i,p⟫ ⟪A i,q⟫ (σ i)
    simpa only [Real.norm_eq_abs,sq_abs,input,← inner_add_right,← inner_sub_right,e,
      Real.norm_eq_abs,sq_abs] using h
  refine ⟨fun i => if ⟪A i,p⟫^2 ≤ ⟪A i,q⟫^2 then swap a b else 1,?_⟩
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs with h
  · rw [min_eq_left h,(testRow ab p q (A i)).2]
  simp only [min_eq_right (le_of_not_ge h),Perm.one_apply,(testRow ab p q (A i)).1]

variable {A : I → E} {L U : ℝ} [Nontrivial P]

omit [DecidableEq P] in
theorem obstruction (lo : Lower P A L) (hi : Upper P A U)
    {f g : I → ℝ} (hf : present A f) (hg : present A g) :
    L^2 * min (energy f) (energy g) ≤ U^2 * wedge f g := by
  classical
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨a,b,ab⟩ := exists_pair_ne P
  obtain ⟨σ,hσ⟩ := (exactRows ab p q A).2
  obtain ⟨τ,hτ⟩ := lo (cloud a b (p+q)) (cloud a b (p-q)) σ
  rw [← hσ] at hτ
  simp only [hp,hq] at hτ
  have e : L^2 * min (‖p‖^2) (‖q‖^2) ≤ wedge f g := by
    linarith [(mul_le_mul_of_nonneg_left (lowerPair ab p q τ) (sq_nonneg L)).trans hτ]
  have s := upperIff.mp hi p
  have t := upperIff.mp hi q
  simp only [hp,hq] at s t
  have k : min (energy f) (energy g) ≤ U^2 * min (‖p‖^2) (‖q‖^2) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg U)]
    exact min_le_min s t
  refine (mul_le_mul_of_nonneg_left k (sq_nonneg L)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg U)

end
end CS122
#print axioms CS122.exactRows
#print axioms CS122.obstruction
