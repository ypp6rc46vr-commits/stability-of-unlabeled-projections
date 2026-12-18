import Check119.R122BarrierMetric
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Equiv Real
variable {P : Type} [Fintype P] {a b : P} {u v : E}
variable {A : I → E} {L U s : ℝ} {d r : ℕ} [Nontrivial P]

theorem barrier (dim : finrank ℝ E = d) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (m : Fintype.card I = 2*d-2+r)
    (e : energy A ≤ (d:ℝ)*s^2) (low : Lower P A L) :
    ((d+r:ℝ)^3 * L^2 ≤ 8*π^2*s^2*r^3) := by
  by_cases lt : r < d
  · obtain ⟨J,u,v,_,p,q⟩ := axes A d r dim hd hr lt m s e
    exact (mul_le_mul_of_nonneg_left (lowerByLoss low p) (by positivity)).trans q
  have l := scaleLow low
  rw [dim] at l
  have c : L^2 ≤ s^2 := le_of_mul_le_mul_left (l.trans e) (by exact_mod_cast (by omega : 0 < d))
  have u : (d+r:ℝ) ≤ 2*r := by exact_mod_cast (by omega : d+r ≤ 2*r)
  have k := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ (d+r:ℝ) by positivity) u 3) c
    (sq_nonneg _) (by positivity)
  have t : 1 ≤ π^2 := by
    have z : |sin (π/2)| ≤ |π/2| := abs_sin_le_abs
    rw [sin_pi_div_two,abs_one,abs_of_pos (by positivity)] at z
    nlinarith
  linarith [mul_le_mul_of_nonneg_right t (show 0 ≤ 8*s^2*r^3 by positivity)]

theorem distortion (dim : finrank ℝ E = d) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (m : Fintype.card I = 2*d-2+r)
    (low : Lower P A L) (high : Upper P A U) (p : 0 < L) :
    (d+r:ℝ)^3 ≤ 8*π^2*(U/L)^2*r^3 := by
  have e := scaleHigh high
  rw [dim] at e
  have b := barrier dim hd hr m e low
  rw [div_pow,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact b

theorem critical (dim : finrank ℝ E = d) (hd : 2 ≤ d)
    (m : Fintype.card I = 2*d) (low : Lower P A L) (high : Upper P A U) (p : 0 < L) :
    (d+2:ℝ)^3 ≤ (8*π*(U/L))^2 := by
  have b := distortion dim hd (show 1 ≤ 2 by decide) (by omega : Fintype.card I = 2*d-2+2) low high p
  norm_num at b
  linarith

end
end R122Barrier
#print axioms R122Barrier.barrier
#print axioms R122Barrier.distortion
#print axioms R122Barrier.critical
