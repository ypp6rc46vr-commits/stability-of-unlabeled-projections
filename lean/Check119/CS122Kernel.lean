import Check119.CS122Pair
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

variable {D : ℕ} {R : V → ℝ}

theorem kernelTrace (p : Fin (D+1) → V → ℝ) (w : I → V) (l : I → ℝ)
    (one : ∀ j, energy (fun i => l i * p j (w i)) = 1) :
    (∑ i, (l i)^2 * ∑ j,(p j (w i))^2) = (D:ℝ)+1 := by
  simp_rw [mul_sum,← mul_pow]
  rw [sum_comm]
  unfold energy at one
  simp [one]

theorem kernelEval (p : Fin (D+1) → V → ℝ) (w : I → V) (l : I → ℝ)
    (F : V → ℝ) (c : Fin (D+1) → ℝ) (rep : ∀ x, F x = ∑ j,p j x * c j)
    (iso : energy (fun i => l i * F (w i)) = ∑ j,(c j)^2) :
    ∀ x, F x ^ 2 ≤ (∑ j,(p j x)^2) * energy (fun i => l i * F (w i)) := by
  intro x
  rw [iso,rep]
  exact sum_mul_sq_le_sq_mul_sq _ (fun j => p j x) c

theorem axes (hD : 0 < D) (pos : ∀ x, x ≠ 0 → 0 < R x)
    (hom : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x)
    (mx : ∀ x y, R x = 1 → R y = 1 → |det x y| ≤ 1) :
    ∀ x y, det x y ^ (2*D) ≤ R x * R y := by
  have z : R 0 = 0 := by simpa [zero_pow (by omega : 2*D ≠ 0)] using hom 0 0
  intro x y
  by_cases x0 : x=0
  · simp [x0,z,det,zero_pow (by omega : 2*D ≠ 0)]
  by_cases y0 : y=0
  · simp [y0,z,det,zero_pow (by omega : 2*D ≠ 0)]
  let a := unitScale (R x) (2*D)
  let b := unitScale (R y) (2*D)
  have sa : a^(2*D)*R x = 1 := scale _ _ (pos x x0) (by omega)
  have sb : b^(2*D)*R y = 1 := scale _ _ (pos y y0) (by omega)
  have p := mx (a • x) (b • y) (by rw [hom,sa]) (by rw [hom,sb])
  have e : det (a • x) (b • y) = a*b*det x y := by simp [det];ring
  have h := pow_le_pow_left₀ (abs_nonneg _) p (2*D)
  rw [pow_mul,sq_abs,← pow_mul,e,mul_pow,mul_pow,one_pow] at h
  have k := mul_le_mul_of_nonneg_right h (mul_pos (pos _ x0) (pos _ y0)).le
  calc
    _ = (a^(2*D)*R x)*(b^(2*D)*R y)*det x y^(2*D) := by rw [sa,sb,one_mul,one_mul]
    _ ≤ _ := by linarith

end
end CS122
#print axioms CS122.kernelTrace
#print axioms CS122.kernelEval
#print axioms CS122.axes
