import Check119.CS122Unit
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

def det (x y : V) := x.1*y.2-x.2*y.1
def dp (x y : V) := x.1*y.1+x.2*y.2
def pureVec (D : ℕ) (w : I → V) (l : I → ℝ) (x : V) (i : I) := l i * (dp x (w i))^D

theorem powerPos (D : ℕ) (w : I → V) (l : I → ℝ)
    {i j : I} (hi : l i ≠ 0) (hj : l j ≠ 0) (h : det (w i) (w j) ≠ 0) :
    ∀ x : V, x ≠ 0 → 0 < energy (pureVec D w l x) := by
  intro x hx
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_cases e : dp x (w i) = 0
  · have k : dp x (w j) ≠ 0 := by
      intro q
      apply hx
      unfold dp at e q
      ext
      · apply (mul_eq_zero.mp (show x.1 * det (w i) (w j) = 0 by
          unfold det; linear_combination (w j).2 * e - (w i).2 * q)).resolve_right h
      apply (mul_eq_zero.mp (show x.2 * det (w i) (w j) = 0 by
        unfold det;linear_combination (w i).1 * q - (w j).1 * e)).resolve_right h
    exact ⟨j,mem_univ _,sq_pos_of_ne_zero (mul_ne_zero hj (pow_ne_zero _ k))⟩
  exact ⟨i,mem_univ _,sq_pos_of_ne_zero (mul_ne_zero hi (pow_ne_zero _ e))⟩

theorem powerHom (D : ℕ) (w : I → V) (l : I → ℝ) (c : ℝ) (x : V) :
    energy (pureVec D w l (c • x)) = c^(2*D) * energy (pureVec D w l x) := by
  rw [energy,energy,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : dp (c • x) (w i) = c * dp x (w i) := by simp [dp];ring
  unfold pureVec
  rw [e,mul_pow c, Nat.mul_comm 2 D,pow_mul]
  ring

theorem overlapSingle (D : ℕ) (x y l : ℝ) :
    (2:ℝ)^(2*D)*min ((l*x^D)^2) ((l*y^D)^2) ≤ (l*(x+y)^D)^2+(l*(x-y)^D)^2 := by
  have e (z : ℝ) : (l * z^D)^2 = l^2 * |z|^(2*D) := by rw [mul_pow,pow_mul,sq_abs,← pow_mul,← pow_mul,Nat.mul_comm D]
  simp only [e,← mul_min_of_nonneg _ _ (sq_nonneg l),← mul_add]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
  have b : 2*min |x| |y| ≤ max |x+y| |x-y| := by
    have m : 2*min |x| |y| ≤ |x|+|y| := by linarith [min_le_left |x| |y|,min_le_right |x| |y|]
    refine m.trans ?_
    rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k
    · rw [abs_of_nonneg h,abs_of_nonneg k];exact (le_abs_self _).trans (le_max_left _ _)
    · rw [abs_of_nonneg h,abs_of_nonpos k,← sub_eq_add_neg];exact (le_abs_self _).trans (le_max_right _ _)
    · rw [abs_of_nonpos h,abs_of_nonneg k,show -x+y=-(x-y) by ring];exact (neg_le_abs _).trans (le_max_right _ _)
    rw [abs_of_nonpos h,abs_of_nonpos k,← neg_add];exact (neg_le_abs _).trans (le_max_left _ _)
  have r := pow_le_pow_left₀ (by positivity) b (2*D)
  rw [mul_pow] at r
  have mono : MonotoneOn (fun z : ℝ => z ^ (2*D)) (Set.Ici 0) :=
    fun _ h _ _ k => pow_le_pow_left₀ h k _
  rw [← mono.map_min (abs_nonneg x) (abs_nonneg y)]
  refine r.trans ?_
  rcases le_total |x+y| |x-y| with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)

theorem overlap (D : ℕ) (w : I → V) (l : I → ℝ) (x y : V) :
    (2:ℝ)^(2*D)*wedge (pureVec D w l x) (pureVec D w l y) ≤
      energy (pureVec D w l (x+y)) + energy (pureVec D w l (x-y)) := by
  rw [wedge,mul_sum,energy,energy,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have e : dp (x+y) (w i) = dp x (w i)+dp y (w i) := by simp [dp];ring
  have g : dp (x-y) (w i) = dp x (w i)-dp y (w i) := by simp [dp];ring
  unfold pureVec
  rw [e,g]
  exact overlapSingle D _ _ _

end
end CS122
#print axioms CS122.powerPos
#print axioms CS122.powerHom
#print axioms CS122.overlapSingle
#print axioms CS122.overlap
