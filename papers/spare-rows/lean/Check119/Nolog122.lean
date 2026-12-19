import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Nolog122
open Finset

theorem powers (p r : ℝ) (hp : 0 < p) (eq : p*(p+3)=r*(p+2)) :
    1/2 < (p+2)/(p+3) ∧ r < p+3 ∧ r*((p+2)/(p+3))=p ∧
    (p+2)/(p+3)*(1+1/(p+2))=1 ∧
    (1-(p+2)/(p+3))*(p+2)=(p+2)/(p+3) := by
  have h : r < p+3 := by
    apply (mul_lt_mul_iff_left₀ (show 0<p+2 by linarith)).mp
    nlinarith
  refine ⟨?_,h,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by linarith : 0<p+3)];linarith
  · field_simp;linarith
  · field_simp;ring
  · field_simp;ring

-- Mark the cuts before superposing the circular partitions.
theorem cuts {I J : Type} [DecidableEq J] (G : Finset I) (C : I → Finset J)
    (base : Finset J) :
    (base ∪ G.biUnion C).card ≤ base.card + ∑ i∈G,(C i).card :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)

-- Dense intervals may be charged the global extra cuts only once.
theorem remains (n removed r a b : ℕ)
    (ha : 4*r*a ≤ n) (h : 4*(removed + r*b) ≤ n) :
    n ≤ 2*(n - (removed + r*(a+b))) := by
  rw [mul_add];rw [mul_assoc] at ha;omega

-- Count witnesses for each source, and the possible sources per witness.
theorem recount {I J : Type} [DecidableEq J] (T : Finset I) (W : Finset J)
    (w : I → Finset J) (a b : ℕ) (inside : ∀ i∈T, w i ⊆ W)
    (low : ∀ i∈T, a ≤ (w i).card)
    (high : ∀ j∈W, (T.filter fun i => j∈w i).card ≤ b) :
    T.card*a ≤ W.card*b := by
  calc
    _ = ∑ _∈T,a := by simp
    _ ≤ ∑ i∈T, (w i).card := sum_le_sum low
    _ = ∑ i∈T,∑ j∈W, if j∈w i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside i hi)]
      simp
    _ = ∑ j∈W,∑ i∈T, if j∈w i then 1 else 0 := sum_comm
    _ ≤ ∑ _∈W,b := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter];simpa using high j hj
    _ = _ := by simp

theorem geo (b g t u v c x : ℝ) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hx : 0 < x)
    (ha : b * g * u ≤ t) (he : v-u ≤ u*(c*g/x)) :
    b*(v-u) ≤ c*t/x := by
  calc
    _ ≤ b*(u*(c*g/x)) := mul_le_mul_of_nonneg_left he hb
    _ = c*(b*g*u)/x := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hc) hx.le

theorem isolated (d t D z : ℝ) (hd : 0 < d)
    (hu : 0 < D) (hz : 0 < z) (budget : (t*z)^2 ≤ d*D^2) :
    (t/D)^2/d ≤ 1/z^2 := by
  field_simp
  nlinarith [show t^2*z^2 ≤ d*D^2 by simpa [mul_pow] using budget]

theorem mass (A X c T : ℝ) (ha : 0<A) (hx : 0<X)
    (gap : c*X ≤ A*T) : c/A ≤ T/X := by
  rw [div_le_div_iff₀ ha hx];nlinarith

-- The correction annihilates every deleted coordinate, with no independence premise.
theorem correct {I : Type} (J : Finset I) (w : I → I → ℝ) (v : I → ℝ)
    (hit : ∀ i∈J, w i i=1) (miss : ∀ i∈J, ∀ j∈J, j≠i → w j i=0)
    (i : I) (hi : i∈J) : v i - ∑ j∈J,v j * w j i = 0 := by
  rw [sum_eq_single_of_mem i hi,hit i hi,mul_one,sub_self]
  intro j hj ne
  rw [miss i hi j hj ne,mul_zero]

theorem flag {I : Type} (J : Finset I) (c len y : I → ℝ) (z D H : ℝ)
    (hd : 0≤D) (h : ∑ i∈J,|c i| *len i ≤ H)
    (hz : |z|≤D*(1+H)) (hy : ∀ i∈J,|y i|≤D*len i) :
    |z + ∑ i∈J,c i * y i| ≤ D*(1+2*H) := by
  have e : |∑ i∈J,c i * y i| ≤ D*H := by
    calc
      _ ≤ ∑ i∈J,|c i*y i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈J,D*(|c i| *len i) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, mul_left_comm D]
        exact mul_le_mul_of_nonneg_left (hy i hi) (abs_nonneg _)
      _ ≤ D*H := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left h hd
  exact (abs_add_le _ _).trans (by linarith)

end Nolog122
