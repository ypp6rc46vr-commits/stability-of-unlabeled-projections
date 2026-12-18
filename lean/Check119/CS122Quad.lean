import Check119.CS122Disk
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

def quad (p b q : ℝ) (z : ℂ) := (p:ℂ) - b*z + q*z^2

theorem quadCircle {p b q s u v : ℝ} (first : 4*p*q=s^2) (second : (p+q)*b=s*u)
    (third : b^2+(p-q)^2=u^2+v^2) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖quad p b q z‖^2 = (s*z.re-u)^2+v^2 := by
  have c := Complex.sq_norm_sub_sq_re z
  rw [hz,one_pow] at c
  have e : quad p b q z = z * ((↑(p+q:ℝ)*z.re-b) - ↑(p-q:ℝ)*z.im*Complex.I) := by
    apply Complex.ext <;> simp [quad,pow_two]
    · linear_combination p * c
    ring
  rw [e,norm_mul,hz,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp
  linear_combination - (p-q)^2*c + z.re^2*first - 2*z.re*second + third

theorem quadNonzero {p b q : ℝ} (hp : q < p) (hq : 0 ≤ q) (hb : |b| < p+q)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : quad p b q z ≠ 0 := by
  intro he
  have e := congrArg Complex.re he
  have f := congrArg Complex.im he
  simp [quad,pow_two] at e f
  have c := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at c
  by_cases t : z.im = 0
  · let r := |z.re|
    have h : r ≤ 1 := by
      rw [abs_le];constructor <;> nlinarith [sq_nonneg z.im]
    have eq : p+q*r^2 = b*z.re := by
      dsimp only [r];rw [sq_abs];rw [t] at e;linarith
    have less : b*z.re ≤ |b| *r := by rw [show |b| *r=|b*z.re| by rw [abs_mul]];apply le_abs_self
    rcases eq_or_lt_of_le (show 0 ≤ r from abs_nonneg _) with hr|hr
    · rw [← hr] at eq less;linarith
    have k : 0 ≤ (1-r)*(p-q*r) := mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr ((mul_le_of_le_one_right hq h).trans hp.le))
    nlinarith [mul_lt_mul_of_pos_right hb hr]
  have bq : b = 2*q*z.re := sub_eq_zero.mp ((mul_eq_zero.mp (show (b-2*q*z.re)*z.im = 0 by
    linarith)).resolve_right t)
  rw [bq] at e
  linarith [mul_le_mul_of_nonneg_left c hq]

end
end CS122
#print axioms CS122.quadCircle
#print axioms CS122.quadNonzero
