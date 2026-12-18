import Check119.CS122Pair
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
namespace RankCurve122
noncomputable section
open Module
variable {Q R P Z : Type} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
  [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Q] in
theorem smallRange (F : Q →ₗ[ℝ] Z) (lt : finrank ℝ Z < finrank ℝ Q) :
    ∃ q : Q, q ≠ 0 ∧ F q = 0 := by
  have n : ¬ Function.Injective F := fun inj => lt.not_ge (LinearMap.finrank_le_finrank_of_injective inj)
  rw [Function.Injective] at n
  push_neg at n
  obtain ⟨x,y,e,t⟩ := n
  exact ⟨x-y,sub_ne_zero.mpr t,by rw [map_sub,e,sub_self]⟩

omit [FiniteDimensional ℝ Q] in
theorem annihilator (B : Q →ₗ[ℝ] (R →ₗ[ℝ] P)) (E : P →ₗ[ℝ] Z)
    (lt : finrank ℝ R * finrank ℝ (LinearMap.range E) < finrank ℝ Q) :
    ∃ q : Q, q ≠ 0 ∧ ∀ t, E (B q t) = 0 := by
  let G := B.compr₂ E.rangeRestrict
  have k : finrank ℝ (R →ₗ[ℝ] LinearMap.range E) < finrank ℝ Q := by
    rw [finrank_linearMap];exact lt
  obtain ⟨q,n,e⟩ := smallRange G k
  exact ⟨q,n,fun t => congrArg Subtype.val (LinearMap.congr_fun e t)⟩

omit [FiniteDimensional ℝ Q] in
theorem r1 (B : Q →ₗ[ℝ] (R →ₗ[ℝ] P)) (E : P →ₗ[ℝ] Z)
    {d h r : ℕ} (hh : h = d/(r+1)) (q : finrank ℝ Q = d-h+1)
    (t : finrank ℝ R = h) (e : finrank ℝ (LinearMap.range E) ≤ r) :
    ∃ u : Q, u ≠ 0 ∧ ∀ v, E (B u v) = 0 := by
  apply annihilator
  rw [t,q]
  have k : h*(r+1) ≤ d := hh ▸ Nat.div_mul_le_self d (r+1)
  rw [Nat.mul_add,Nat.mul_one] at k
  exact (Nat.mul_le_mul_left h e).trans_lt (by omega)

omit [FiniteDimensional ℝ Q] [FiniteDimensional ℝ R] [FiniteDimensional ℝ Z] in
theorem r3 {S : Type} [Fintype S] (B : Q →ₗ[ℝ] (R →ₗ[ℝ] P)) (E : P →ₗ[ℝ] Z)
    (ev : S → Q →ₗ[ℝ] ℝ) (basisEval : S → R → ℝ)
    (C : (S → ℝ) →ₗ[ℝ] Z)
    (combo : ∀ q v, E (B q v) = C (fun i => ev i q * basisEval i v))
    (q : finrank ℝ Q = Fintype.card S + 1) :
    ∃ u : Q, u ≠ 0 ∧ ∀ v, E (B u v) = 0 := by
  obtain ⟨u,n,e⟩ := smallRange (LinearMap.pi ev) (by simp [q])
  refine ⟨u,n,fun v => ?_⟩
  have a (i) : ev i u = 0 := congrFun e i
  rw [combo,show (fun i => ev i u * basisEval i v) = 0 by ext;simp [a],map_zero]

end
end RankCurve122
#print axioms RankCurve122.smallRange
#print axioms RankCurve122.annihilator
#print axioms RankCurve122.r1
#print axioms RankCurve122.r3
