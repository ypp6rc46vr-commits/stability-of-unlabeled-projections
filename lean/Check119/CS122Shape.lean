import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Check119.CS122Kernel
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}
open Polynomial Polynomial.Chebyshev

theorem cheb (n : ℕ) : (T ℝ n).natDegree ≤ n ∧ (T ℝ n).coeff n = 2^(n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k+2 =>
      obtain ⟨d,t⟩ := ih (k+1) (by omega)
      have a := (ih k (by omega)).1
      have b : ((2:ℝ[X])*X).natDegree ≤ 1 := by compute_degree
      have c := Nat.add_le_add b d
      have e : (T ℝ ((k:ℤ)+2)) = 2*X*T ℝ (↑(k+1:ℕ)) - T ℝ (k:ℤ) := by
        rw [T_add_two];simp
      rw [Nat.cast_add,Nat.cast_ofNat,e]
      constructor
      · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le.trans c).trans (by omega))
          (by omega))
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (show (T ℝ (k:ℤ)).natDegree < k+2 by omega),sub_zero,
        show k+2=1+(k+1) by omega,coeff_mul_add_eq_of_natDegree_le b d,t]
      rw [show 1+(k+1)-1 = k+1 by omega,pow_succ']
      simp

def shape (D : ℕ) (H : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (2*D+1), C (H.coeff j) * T ℝ ((j:ℤ)-D)

theorem shapeDeg (D : ℕ) (H : ℝ[X]) : (shape D H).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [mem_range] at hi
  have e := (cheb ((i:ℤ)-D).natAbs).1
  rw [T_natAbs] at e
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];omega)

theorem shapePeak {D : ℕ} (hd : 0 < D) (H : ℝ[X]) :
    (shape D H).coeff D = 2^(D-1)*(H.coeff 0 + H.coeff (2*D)) := by
  rw [shape,finset_sum_coeff,sum_range_succ,sum_eq_single 0]
  · simp only [coeff_C_mul,Nat.cast_zero,zero_sub,T_neg,Nat.cast_mul,Nat.cast_ofNat,
      show (2:ℤ)*D-D=D by ring,(cheb D).2];ring
  · intro j hj n
    rw [mem_range] at hj
    have e := (cheb ((j:ℤ)-D).natAbs).1
    rw [T_natAbs] at e
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (show (T ℝ ((j:ℤ)-D)).natDegree < D by omega),mul_zero]
  simp [hd]

end
end CS122
#print axioms CS122.cheb
#print axioms CS122.shapeDeg
#print axioms CS122.shapePeak
