import Check119.CS122Shape
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial Polynomial.Chebyshev
def cis (t : ℝ) := Complex.exp (↑t * Complex.I)
theorem cisNorm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cisRe (t : ℝ) : (cis t).re = cos t := by
  simp [cis,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem shapeEval {D : ℕ} {H : ℝ[X]} (h : H.natDegree ≤ 2*D) (t : ℝ) :
    (shape D H).eval (cos t) = (cis (-(D:ℝ)*t)*aeval (cis t) H).re := by
  rw [shape,eval_finset_sum,aeval_eq_sum_range' (Nat.lt_succ_of_le h),mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : cis (-(D:ℝ)*t) * cis t ^ j = cis (((j:ℤ)-D:ℤ)*t) := by
    unfold cis;rw [← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1;push_cast;ring
  rw [eval_mul,eval_C,T_real_cos,Algebra.smul_def,mul_left_comm,e]
  simp [cisRe]

theorem shapeBound {D : ℕ} {H : ℝ → ℝ[X]} {W : ℝ → ℝ}
    (h : Factor D W H) {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : |c| ≤ 1) :
    (shape D (H s)).eval c ^ 2 ≤ W (s*c) := by
  obtain ⟨t,_,rfl⟩ := Real.surjOn_cos (show c ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp hc)
  have e := h.bd s hs.le (cis t) (cisNorm _)
  rw [cisRe] at e
  rw [← e,shapeEval (h.deg s hs.le)]
  have a := Complex.abs_re_le_norm (cis (-(D:ℝ)*t) * aeval (cis t) (H s))
  rw [norm_mul,cisNorm,one_mul] at a
  simpa using pow_le_pow_left₀ (abs_nonneg _) a 2
def amp (D : ℕ) := (alpha^D + (alpha^D)⁻¹)/2

theorem ampPos (D : ℕ) : 0 < amp D := by unfold amp alpha; positivity

theorem ampMax {D : ℕ} {x : ℝ} (hx : alpha^D ≤ x) : amp D ≤ (x+x⁻¹)/2 := by
  have p : 1 ≤ alpha^D := one_le_pow₀ (by unfold alpha;linarith [Real.sqrt_nonneg 2])
  have a : 0 < alpha^D := by linarith
  have px := a.trans_le hx
  have k : 1 ≤ alpha^D*x := one_le_mul_of_one_le_of_one_le p (p.trans hx)
  unfold amp
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr k)]

theorem ampShape {D : ℕ} (hd : 0 < D) {s : ℝ} (hs : 0 < s)
    {W : ℝ → ℝ} {H : ℝ → ℝ[X]} (h : Factor D W H) (high : alpha^D ≤ gain D H s) :
    amp D ≤ (shape D (H s)).coeff D / s^D := by
  refine (ampMax high).trans_eq ?_
  rw [shapePeak hd,gain]
  have q := h.front s hs.le
  have p := h.pos s hs.le
  have e : (2:ℝ)^D=2*2^(D-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
  rw [Nat.mul_comm 2,pow_mul,div_pow,e] at q
  rw [div_pow,e]
  field_simp at q ⊢
  rw [Nat.mul_comm D 2] at q
  linarith

end
end CS122
#print axioms CS122.cisNorm
#print axioms CS122.cisRe
#print axioms CS122.shapeEval
#print axioms CS122.shapeBound
#print axioms CS122.ampPos
#print axioms CS122.ampMax
#print axioms CS122.ampShape
