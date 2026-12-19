import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Windows122
open Finset
variable {I : Type}

-- D y = z, x_i = ⟨z, D e_i⟩. w is the corresponding aligned correlation.
theorem select (J : Finset I) (x y w : I → ℝ) (L R : ℝ)
    (p : 0<L) (q : 0<R) (sz : J.card=R^2) (ne : J.Nonempty)
    (unit : ∑ i∈J,x i*y i=1) (small : ∑ i∈J,y i^2≤1/L^2)
    (err : ∀ i∈J,|x i|-|w i|≤L/(2*R)) :
    ∃ i∈J,L/(2*R)≤|w i| := by
  have h := sum_mul_sq_le_sq_mul_sq J x y
  rw [unit,one_pow] at h
  have t : L^2≤∑ i∈J,x i^2 := by
    have e := h.trans (mul_le_mul_of_nonneg_left small
      (sum_nonneg fun _ _ => sq_nonneg _))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at e
    exact e
  by_contra! bad
  have v (i) (hi : i∈J) : x i^2<(L/R)^2 := by
    have e : |x i|<L/R := by linarith [err i hi,bad i hi,show L/(2*R)=L/R/2 by ring]
    nlinarith [abs_nonneg (x i),sq_abs (x i)]
  have k := sum_lt_sum_of_nonempty ne v
  rw [sum_const,nsmul_eq_mul,sz,div_pow,mul_div_cancel₀ _ (by positivity)] at k
  exact t.not_gt k

theorem partners (J : Finset I) (x : I → ℝ) (L R B : ℝ) (p : 0<L) (q : 0<R)
    (large : ∀ i∈J,L/(2*R)≤|x i|) (budget : ∑ i∈J,x i^2≤25*(B*L)^2) :
    (J.card:ℝ)≤100*R^2*B^2 := by
  have e (i) (h : i∈J) : (L/(2*R))^2≤x i^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (large i h) 2
  have h := (sum_le_sum e).trans budget
  rw [sum_const,nsmul_eq_mul] at h
  field_simp at h
  linarith

theorem capacity (J : Finset I) (x : I → ℝ) (R K h : ℝ)
    (pr : 0<R) (pk : 0<K) (ph : 0<h) (size : (J.card:ℝ)=R^2)
    (cap : ∀ i∈J,|x i|≤2*h/(4*R*K)) (low : h^2≤K^2*∑ i∈J,x i^2) :
    False := by
  have e (i) (u : i∈J) : x i^2≤(2*h/(4*R*K))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap i u) 2
  have z := low.trans (mul_le_mul_of_nonneg_left (sum_le_sum e) (sq_nonneg _))
  rw [sum_const,nsmul_eq_mul,size] at z
  field_simp at z
  linarith

theorem fixedDelete {K M d : ℝ} (k : 0<K) (m : 4*K<M)
    (p : M/2≤K*3/2 ∨ d≤K*3/2+K) : 2*d≤5*K := by rcases p with p|p <;> linarith

theorem angle (z dist : ℝ) (unit : dist=2-2*z) (near : dist≤1) : 1/2≤z := by linarith

theorem margin (d R K C : ℝ) (hd : 0<d) (hr : 0<R) (c : 0<C)
    (k : K≤d^4) (rate : 10*C*R^6≤d) :
    K*C*R^2/d^2≤(d^3/R^3)/(2*R) := by
  field_simp
  linarith only [(show 0<d^5 by positivity),mul_le_mul_of_nonneg_right k (show 0≤2*C*R^6 by positivity),
    mul_le_mul_of_nonneg_left rate (show 0≤d^4 by positivity)]
end Windows122
