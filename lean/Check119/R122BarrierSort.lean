import Check119.R122BarrierPerturb
import Mathlib.Algebra.Order.Rearrangement
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Equiv Real
variable {n : ℕ}
def ordered (f : Fin n → ℝ) := f ∘ Tuple.sort f
def sameOrder (f g : Fin n → ℝ) := (Tuple.sort f).symm.trans (Tuple.sort g)
def rowDist (f g : Fin n → ℝ) := ∑ j, (ordered f j - ordered g j)^2

theorem matched (f g : Fin n → ℝ) :
    (∑ j, (f j-g (sameOrder f g j))^2) = rowDist f g := by
  symm
  exact Fintype.sum_equiv (Tuple.sort f) _ _ (fun j => by simp [sameOrder,ordered])

theorem least (f g : Fin n → ℝ) (σ : Perm (Fin n)) :
    rowDist f g ≤ ∑ j, (f j-g (σ j))^2 := by
  let F := ordered f
  let G := ordered g
  let t := ((Tuple.sort f).trans σ).trans (Tuple.sort g).symm
  have e : (∑ j, (F j-G (t j))^2) = ∑ j, (f j-g (σ j))^2 :=
    Fintype.sum_equiv (Tuple.sort f) _ _ (fun j => by simp [t,F,G,ordered])
  rw [←e]
  change (∑ j, (F j-G j)^2) ≤ _
  have q : ∑ j, F j * G (t j) ≤ ∑ j, F j * G j :=
    ((Tuple.monotone_sort f).monovary (Tuple.monotone_sort g)).sum_mul_comp_perm_le_sum_mul
  have s : ∑ j, G (t j)^2 = ∑ j, G j^2 := Equiv.sum_comp t (fun j => G j^2)
  simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,s]
  linarith

def values (x : E) (X : Fin n → E) (j : Fin n) := ⟪x,X j⟫
def sortCost (A : I → E) (X Y : Fin n → E) := ∑ i, rowDist (values (A i) X) (values (A i) Y)
def bestCost (X Y : Fin n → E) := univ.inf' univ_nonempty (input X Y)

omit [FiniteDimensional ℝ E] in
theorem minOutput (A : I → E) (X Y : Fin n → E) :
    (∃ σ, output A X Y σ = sortCost A X Y) ∧ ∀ σ, sortCost A X Y ≤ output A X Y σ := by
  constructor
  · refine ⟨fun i => sameOrder (values (A i) X) (values (A i) Y),?_⟩
    simp only [output,sortCost,inner_sub_right]
    exact sum_congr rfl fun i _ => matched (values (A i) X) (values (A i) Y)
  intro σ
  simp only [output,sortCost,inner_sub_right]
  exact sum_le_sum fun i _ => least (values (A i) X) (values (A i) Y) (σ i)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem minInput (X Y : Fin n → E) :
    (∃ τ, input X Y τ = bestCost X Y) ∧ ∀ τ, bestCost X Y ≤ input X Y τ := by
  obtain ⟨τ,_,e⟩ := exists_mem_eq_inf' univ_nonempty (input X Y)
  exact ⟨⟨τ,e.symm⟩,fun t => inf'_le _ (mem_univ t)⟩

omit [FiniteDimensional ℝ E] in
theorem sortLower (A : I → E) (L : ℝ) : Lower (Fin n) A L ↔
    ∀ X Y : Fin n → E, L^2 * bestCost X Y ≤ sortCost A X Y := by
  constructor
  · intro h X Y
    obtain ⟨σ,e⟩ := (minOutput A X Y).1
    obtain ⟨τ,t⟩ := h X Y σ
    exact (mul_le_mul_of_nonneg_left ((minInput X Y).2 τ) (sq_nonneg _)).trans (t.trans_eq e)
  intro h X Y σ
  obtain ⟨τ,e⟩ := (minInput X Y).1
  exact ⟨τ,by rw [e];exact (h X Y).trans ((minOutput A X Y).2 σ)⟩

omit [FiniteDimensional ℝ E] in
theorem sortUpper (A : I → E) (U : ℝ) : Upper (Fin n) A U ↔
    ∀ X Y : Fin n → E, sortCost A X Y ≤ U^2 * bestCost X Y := by
  constructor
  · intro h X Y
    obtain ⟨τ,e⟩ := (minInput X Y).1
    obtain ⟨σ,t⟩ := h X Y τ
    rw [← e]
    exact ((minOutput A X Y).2 σ).trans t
  intro h X Y τ
  obtain ⟨σ,e⟩ := (minOutput A X Y).1
  exact ⟨σ,by rw [e];exact (h X Y).trans (mul_le_mul_of_nonneg_left ((minInput X Y).2 τ) (sq_nonneg _))⟩

end
end R122Barrier
#print axioms R122Barrier.matched
#print axioms R122Barrier.least
#print axioms R122Barrier.minOutput
#print axioms R122Barrier.minInput
#print axioms R122Barrier.sortLower
#print axioms R122Barrier.sortUpper
