import Check119.CS122Real
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial

def polar (D : ℕ) (s : ℝ) (P : ℝ[X]) (x : V) :=
  ∑ j ∈ range (D+1), P.coeff j * (x.1/s)^j * x.2^(D-j)

theorem horizontal (D : ℕ) (s : ℝ) (P : ℝ[X]) :
    polar D s P (1,0) = P.coeff D / s^D := by
  unfold polar
  rw [sum_eq_single D]
  · simp [div_eq_mul_inv]
  · intro j hj n
    rw [mem_range] at hj
    simp [zero_pow (by omega : D-j ≠ 0)]
  simp

theorem chart {D : ℕ} {P : ℝ[X]} (deg : P.natDegree ≤ D)
    (s c y : ℝ) (z : s ≠ 0) : polar D s P (s*c*y,y) = y^D * P.eval c := by
  rw [polar,eval_eq_sum_range' (Nat.lt_succ_of_le deg),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e : s*c*y/s = c*y := by field_simp
  simp only [e,mul_pow]
  have k : y^j * y^(D-j) = y^D := by rw [← pow_add,Nat.add_sub_of_le (by simp at hj;omega)]
  linear_combination P.coeff j * c^j * k

theorem sector {D : ℕ} {H : ℝ → ℝ[X]} {R : V → ℝ}
    (h : Factor D (fun x => R (x,1)) H) {s : ℝ} (hs : 0 < s)
    (hom : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x)
    {x y : ℝ} (b : |x| ≤ s*|y|) :
    polar D s (shape D (H s)) (x,y) ^ 2 ≤ R (x,y) := by
  obtain ⟨c,hc,e⟩ : ∃ c, |c| ≤ 1 ∧ x=s*c*y := by
    by_cases n : y=0
    · simp [n] at b
      exact ⟨0,by norm_num,by simp [b]⟩
    exact ⟨x/(s*y),by rw [abs_div,abs_mul,abs_of_pos hs,div_le_iff₀ (by positivity),one_mul];exact b,
      by field_simp⟩
  have k := shapeBound h hs hc
  rw [e,chart (shapeDeg D (H s)) s c y hs.ne',mul_pow,
    show R (s*c*y,y) = y^(2*D)*R (s*c,1) from (by
      rw [← hom];congr 1; ext <;> simp [mul_comm]),← pow_mul,Nat.mul_comm D 2]
  exact mul_le_mul_of_nonneg_left k (by rw [pow_mul];positivity)

end
end CS122
#print axioms CS122.horizontal
#print axioms CS122.chart
#print axioms CS122.sector
