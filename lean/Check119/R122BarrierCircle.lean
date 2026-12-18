import Check119.R122BarrierEnergy
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace R122Barrier
noncomputable section
open Finset Real
variable {l : ℕ} [NeZero l]
def wrap (i j : Fin l) : ℝ := if l ≤ i.val+j.val then 1 else 0
def ahead (f : Fin l → ℝ) (i j : Fin l) := f (i+j) + wrap i j * π

theorem cycleSum (f : Fin l → ℝ) (j : Fin l) :
    ∑ i, (ahead f i j - f i) = j.val * π := by
  have e (i : Fin l) :
      ((i+j).val:ℝ) + wrap i j * l = (i.val:ℝ) + j.val := by
    rw [Fin.val_add_eq_ite,wrap]
    split
    · rename_i h;rw [Nat.cast_sub h,Nat.cast_add];ring
    rw [Nat.cast_add];ring
  have z := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  have shift (a : Fin l → ℝ) : ∑ i, a (i+j) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.addRight j) a
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,shift (fun i => (i.val:ℝ))] at z
  have w : ∑ i, wrap i j = j.val := by
    apply mul_right_cancel₀ (show (l:ℝ) ≠ 0 by exact_mod_cast NeZero.ne l)
    linarith
  simp only [ahead,sum_sub_distrib,sum_add_distrib,shift,← sum_mul,w]
  ring

omit [NeZero l] in
theorem monotoneArc (f : Fin l → ℝ) (mono : Monotone f)
    (rng : ∀ j, 0 ≤ f j ∧ f j ≤ π) (i p q : Fin l) (le : p ≤ q) :
    ahead f i p ≤ ahead f i q := by
  have k : p.val ≤ q.val := le
  unfold ahead wrap
  split_ifs with a b
  · have e : i+p ≤ i+q := by
      rw [Fin.le_def,Fin.val_add_eq_ite,Fin.val_add_eq_ite];split_ifs;omega
    exact add_le_add_right (mono e) _
  · omega
  · linarith [(rng (i+p)).2,(rng (i+q)).1]
  have e : i+p ≤ i+q := by
    rw [Fin.le_def,Fin.val_add_eq_ite,Fin.val_add_eq_ite];split_ifs;omega
  exact add_le_add_right (mono e) _

theorem shortArc (f : Fin l → ℝ) (mono : Monotone f)
    (rng : ∀ j, 0 ≤ f j ∧ f j ≤ π) (r : Fin l) :
    ∃ (i : Fin l) (a : ℝ), ∀ j ≤ r, 2 * l * |ahead f i j - a| ≤ r.val * π := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (fun i => ahead f i r - f i) univ_nonempty
  have u := sum_le_sum h
  rw [cycleSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  refine ⟨i,(f i + ahead f i r)/2, fun j hj => ?_⟩
  have lo := monotoneArc f mono rng i 0 j (Fin.zero_le _)
  rw [show ahead f i 0 = f i by simp [ahead,wrap,not_le.mpr i.isLt]] at lo
  have hi := monotoneArc f mono rng i j r hj
  have p : 0 ≤ (l:ℝ) := by positivity
  rcases le_total (ahead f i j) ((f i+ahead f i r)/2) with k|k
  · rw [abs_of_nonpos (sub_nonpos.mpr k)]
    linarith [mul_le_mul_of_nonneg_left lo p]
  rw [abs_of_nonneg (sub_nonneg.mpr k)]
  linarith [mul_le_mul_of_nonneg_left hi p]

end
end R122Barrier
#print axioms R122Barrier.cycleSum
#print axioms R122Barrier.monotoneArc
#print axioms R122Barrier.shortArc
