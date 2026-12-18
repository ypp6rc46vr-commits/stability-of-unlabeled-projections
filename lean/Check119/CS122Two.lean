import Check119.CS122Dual
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Equiv
def center (X Y : Fin 2 → E) := X 0 + X 1 - (Y 0 + Y 1)
def axis (X Y : Fin 2 → E) (τ : Perm (Fin 2)) := X 0-Y (τ 0)-(X 1-Y (τ 1))

theorem casesTwo (τ : Perm (Fin 2)) :
    (τ 0=0 ∧ τ 1=1) ∨ (τ 0=1 ∧ τ 1=0) := by
  have h := τ.injective.ne (by decide : (0:Fin 2) ≠ 1)
  omega

omit [InnerProductSpace ℝ E] in
theorem cent (X Y : Fin 2 → E) (τ : Perm (Fin 2)) :
    center X Y = X 0 - Y (τ 0) + (X 1 - Y (τ 1)) := by
  unfold center
  rcases casesTwo τ with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> abel

theorem inCost (X Y : Fin 2 → E) (τ : Perm (Fin 2)) :
    2*input X Y τ = ‖center X Y‖^2 + ‖axis X Y τ‖^2 := by
  rw [input,Fin.sum_univ_two,cent X Y τ,axis,norm_add_sq_real,norm_sub_sq_real (X 0-Y (τ 0)) (X 1-Y (τ 1))];ring

theorem outCost (A : I → E) (X Y : Fin 2 → E) (σ : I → Perm (Fin 2)) :
    2*output A X Y σ = (∑ i, ⟪A i,center X Y⟫^2) + ∑ i, ⟪A i,axis X Y (σ i)⟫^2 := by
  rw [output,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two,cent X Y (σ i),axis,inner_add_right,inner_sub_right (A i) (X 0-Y (σ i 0)) (X 1-Y (σ i 1))]
  ring

theorem twoLower {A : I → E} {L : ℝ}
    (iso : ∀ p, (∑ i, ⟪A i,p⟫^2) = ‖p‖^2)
    (bound : ∀ p q, L^2*min (‖p‖^2) (‖q‖^2) ≤ wedge (fun i => ⟪A i,p⟫) (fun i => ⟪A i,q⟫))
    (l : L^2 ≤ 1) : Lower (Fin 2) A L := by
  intro X Y σ
  let s := swap (0:Fin 2) 1
  have a := bound (axis X Y 1) (axis X Y s)
  have b : L^2 * min (‖axis X Y 1‖^2) (‖axis X Y s‖^2) ≤ ∑ i,⟪A i,axis X Y (σ i)⟫^2 := by
    refine a.trans (sum_le_sum fun i _ => ?_)
    rcases casesTwo (σ i) with ⟨e,f⟩|⟨e,f⟩
    · apply le_trans (min_le_left _ _);simp [axis,e,f]
    apply le_trans (min_le_right _ _);simp [axis,s,e,f]
  obtain ⟨τ,e⟩ : ∃ τ, min (‖axis X Y 1‖^2) (‖axis X Y s‖^2) = ‖axis X Y τ‖^2 := by
    rcases min_choice (‖axis X Y 1‖^2) (‖axis X Y s‖^2) with p|p
    · exact ⟨1,p⟩
    exact ⟨s,p⟩
  rw [e] at b
  refine ⟨τ,?_⟩
  have c := outCost A X Y σ
  rw [iso] at c
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖center X Y‖),congrArg (L^2 * ·) (inCost X Y τ)]

end
end CS122
#print axioms CS122.casesTwo
#print axioms CS122.cent
#print axioms CS122.inCost
#print axioms CS122.outCost
#print axioms CS122.twoLower
