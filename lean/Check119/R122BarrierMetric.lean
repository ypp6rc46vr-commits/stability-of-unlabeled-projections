import Check119.R122BarrierCloud
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Equiv Real
variable {P : Type} [Fintype P] {a b : P} {u v : E}
variable {A : I → E} {L U : ℝ}

def Lower (P : Type) [Fintype P] (A : I → E) (L : ℝ) :=
  ∀ (X Y : P → E) (σ : I → Perm P), ∃ τ : Perm P, L^2 * input X Y τ ≤ output A X Y σ
def Upper (P : Type) [Fintype P] (A : I → E) (U : ℝ) :=
  ∀ (X Y : P → E) (τ : Perm P), ∃ σ : I → Perm P, output A X Y σ ≤ U^2 * input X Y τ

omit [FiniteDimensional ℝ E] in
theorem constantCost (A : I → E) (x : E) (σ : I → Perm P) :
    output A (fun _ => x) 0 σ = Fintype.card P * ∑ i, ⟪A i,x⟫^2 := by
  simp [output,mul_sum]

omit [FiniteDimensional ℝ E] in
theorem upperIff [Nonempty P] :
    Upper P A U ↔ ∀ x, (∑ i, ⟪A i,x⟫^2) ≤ U^2 * ‖x‖^2 := by
  constructor
  · intro h x
    obtain ⟨σ,z⟩ := h (fun _ => x) 0 1
    rw [constantCost] at z
    simp only [input,Pi.zero_apply,sub_zero,sum_const,card_univ,nsmul_eq_mul] at z
    rw [mul_left_comm (U^2)] at z
    exact le_of_mul_le_mul_left z (by exact_mod_cast Fintype.card_pos)
  intro h X Y τ
  refine ⟨fun _ => τ,?_⟩
  rw [input,output,sum_comm,mul_sum]
  exact sum_le_sum fun j _ => h _

omit [FiniteDimensional ℝ E] in
theorem translated [Nonempty P] (h : Lower P A L) (x : E) :
    L^2 * ‖x‖^2 ≤ ∑ i, ⟪A i,x⟫^2 := by
  obtain ⟨τ,q⟩ := h (fun _ => x) 0 (fun _ => 1)
  rw [constantCost] at q
  simp only [input,Pi.zero_apply,sub_zero,sum_const,card_univ,nsmul_eq_mul] at q
  rw [mul_left_comm (L^2)] at q
  exact le_of_mul_le_mul_left q (by exact_mod_cast Fintype.card_pos)

theorem scaleLow [Nonempty P] (h : Lower P A L) :
    (finrank ℝ E:ℝ) * L^2 ≤ energy A := by
  rw [← parseval]
  have q := sum_le_sum (s:=univ) (fun k _ => translated h (stdOrthonormalBasis ℝ E k))
  simpa using q

theorem scaleHigh [Nonempty P] (h : Upper P A U) :
    energy A ≤ (finrank ℝ E:ℝ) * U^2 := by
  rw [← parseval]
  have q := sum_le_sum (s:=univ) (fun k _ => upperIff.mp h (stdOrthonormalBasis ℝ E k))
  simpa using q

omit [FiniteDimensional ℝ E] in
theorem lowerByLoss [Nontrivial P] (h : Lower P A L) {J : Finset I} (p : Pair A J u v) :
    L^2 ≤ loss A J u := by
  classical
  obtain ⟨a,b,d⟩ := exists_pair_ne P
  obtain ⟨σ,q⟩ := witness d p
  obtain ⟨τ,y⟩ := h _ _ σ
  rw [eight d p.1 p.2.1,q] at y
  linarith

end
end R122Barrier
#print axioms R122Barrier.constantCost
#print axioms R122Barrier.upperIff
#print axioms R122Barrier.translated
#print axioms R122Barrier.scaleLow
#print axioms R122Barrier.scaleHigh
#print axioms R122Barrier.lowerByLoss
