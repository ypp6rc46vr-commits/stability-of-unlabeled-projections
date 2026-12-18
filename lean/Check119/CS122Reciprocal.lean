import Check119.CS122Outer
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial

theorem edgeNorm (P : ℝ[X]) (h : 0 < P.coeff 0) : ‖aeval (0:ℂ) P‖ = P.coeff 0 := by
  have e := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) (0:ℝ) P
  simpa [← coeff_zero_eq_eval_zero,abs_of_pos h] using congrArg norm e

theorem reciprocal {D : ℕ} {R : V → ℝ} {H J : ℝ → ℝ[X]}
    (h : Factor D (fun x => R (x,1)) H) (j : Factor D (fun x => R (1,x)) J)
    (d : ∀ x y, det x y ^ (2*D) ≤ R x * R y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (st : s*t = 1) :
    (alpha/2)^(2*D) ≤ (H s).coeff 0 * (J t).coeff 0 := by
  let F (z : ℂ) := test z ^ (2*D)
  let G (z : ℂ) := aeval z (H s) * aeval (-z) (J t)
  have df : Differentiable ℂ F := by unfold F test; fun_prop
  have dg : Differentiable ℂ G := (H s).differentiable_aeval.mul
    ((J t).differentiable_aeval.comp differentiable_id.neg)
  have gn (z) (hz : ‖z‖ ≤ 1) : G z ≠ 0 :=
    mul_ne_zero (h.disk s hs.le z hz) (j.disk t ht.le (-z) (by simpa using hz))
  have ineq (z : ℂ) (hz : ‖z‖ = 1) : ‖F z‖ ≤ ‖G z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have v := d (s*z.re,1) (1,t*(-z).re)
    have e : det (s*z.re,1) (1,t*(-z).re) = -(1+z.re^2) := by
      simp only [det,Complex.neg_re];linear_combination -z.re^2*st
    rw [e,show (-(1+z.re^2))^(2*D) = (1+z.re^2)^(2*D) by rw [pow_mul,neg_sq,pow_mul]] at v
    unfold F G
    rw [norm_pow,← pow_mul,Nat.mul_comm (2*D),pow_mul,circle z hz,norm_mul,mul_pow,
      h.bd _ hs.le _ hz,j.bd _ ht.le _ (by simpa using hz)]
    exact v
  have a := compareDisk df dg gn ineq
  unfold F G at a
  rw [norm_pow,norm_mul,neg_zero,edgeNorm _ (h.pos _ hs.le),edgeNorm _ (j.pos _ ht.le)] at a
  have z : ‖test 0‖ = alpha/2 := by simp [test,abs_of_pos (show 0 < alpha by unfold alpha;positivity)]
  rwa [z] at a

end
end CS122
#print axioms CS122.edgeNorm
#print axioms CS122.reciprocal
