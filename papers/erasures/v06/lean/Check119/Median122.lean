import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Median122
open Finset
-- The extra row b has zero value on the selected polynomial.
theorem addAnchor {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι)
    (f g : ι → ℝ) (z : f b=0) (h : ∀ i∈S, f i^2=g i^2) :
    ∑ i ∈ insert b S, f i^2 = ∑ i ∈ S, g i^2 := by
  rw [← sum_congr (s₁:=S) (s₂:=S) rfl h]
  by_cases e : b∈S
  · rw [insert_eq_of_mem e]
  · rw [sum_insert e,z];ring

theorem largest (H hi lo m u r : ℝ) (a : H≤hi) (b : 0≤H) (c : 0≤m)
    (d : 0≤lo) (f : 1≤m*H*u) (g : lo*u≤r) (n : 0≤u) :
    lo≤m*hi*r := by
  have j := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a n) c
  have t : 1≤m*hi*u := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left t d,
    mul_le_mul_of_nonneg_left g (mul_nonneg c (b.trans a))]

-- C3 includes arbitrary post-selection real weights.
theorem post {ι : Type} (I : Finset ι) (p R a : ι → ℝ) (v : ℝ)
    (h : ∀ i∈I,p i^2≤v^2*R i^2) :
    ∑ i ∈ I, (a i*p i)^2 ≤ v^2*∑ i ∈ I,(a i*R i)^2 := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg (a i))]

theorem frobenius (lo hi F v d : ℝ) (s : lo^2≤v^2*F) (b : F≤d*hi^2) :
    lo^2≤v^2*d*hi^2 := by
  rw [mul_assoc]
  exact s.trans (mul_le_mul_of_nonneg_left b (sq_nonneg v))

-- d is the original distance, before removal of a length e.
theorem segment (d e whole kept gone ε : ℝ)
    (h : d*whole=(d-e)*kept+e*gone) (c : 0≤e)
    (b : |gone-kept|≤2*ε) : |d*(whole-kept)|≤e*(2*ε) := by
  rw [show d*(whole-kept)=e*(gone-kept) by linarith,abs_mul,abs_of_nonneg c]
  exact mul_le_mul_of_nonneg_left b c

theorem widths (a u T B : ℝ) (p : 0<a) (w : u=a*(T-B)) :
    -u/a+T=B := by
  rw [w, neg_div, mul_div_cancel_left₀ _ p.ne']
  linarith

theorem absorb (G L A B : ℝ) (h : A≤G) (g : B≤G) (l : L≤(A+B)/2) :
    L-G≤0 := by linarith

end Median122
