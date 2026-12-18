import Mathlib.Analysis.Complex.AbsMax
import Check119.CS122Small
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}
open Metric
def alpha : ℝ := 1+√2
def test (z : ℂ) := ((alpha:ℂ) + (↑(√(2:ℝ)) - (1:ℂ))*z^2)/2

theorem circle (z : ℂ) (hz : ‖z‖ = 1) : ‖test z‖^2 = 1 + z.re^2 := by
  have c := Complex.sq_norm_sub_sq_re z
  rw [hz,one_pow] at c
  have e : test z = z * (↑(√(2:ℝ)) * z.re - z.im * Complex.I) := by
    apply Complex.ext <;> simp [test,alpha,pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im]
    · linear_combination ((1+√2)/2) * c
    ring
  rw [e,norm_mul,hz,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp
  nlinarith [congrArg (fun x : ℝ => x * z.re^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem compareDisk {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (hn : ∀ z, ‖z‖ ≤ 1 → G z ≠ 0)
    (h : ∀ z, ‖z‖ = 1 → ‖F z‖ ≤ ‖G z‖) : ‖F 0‖ ≤ ‖G 0‖ := by
  have hd : DifferentiableOn ℂ (fun z => F z/G z) (closure (ball (0:ℂ) 1)) := by
    refine hf.differentiableOn.div hg.differentiableOn fun z hz => hn z ?_
    simpa [mem_closedBall] using (closure_ball_subset_closedBall hz)
  have hb : ∀ z ∈ frontier (ball (0:ℂ) 1), ‖F z/G z‖ ≤ 1 := by
    rw [frontier_ball _ one_ne_zero]
    intro z hz
    have e : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn z e.le)),one_mul]
    exact h z e
  have t := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hd.diffContOnCl hb (subset_closure (mem_ball_self (by norm_num : (0:ℝ) < 1)))
  simpa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn 0 (by simp)))] using t
end
end CS122
#print axioms CS122.circle
#print axioms CS122.compareDisk
