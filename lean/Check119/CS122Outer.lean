import Mathlib.Analysis.Complex.Polynomial.Basic
import Check119.CS122Factor
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}
open Polynomial

theorem outerFactor {D : ℕ} {P : ℝ[X]} (m : P.Monic) (h : P.natDegree = 2*D)
    (pos : ∀ x, 0 < P.eval x) : ∃ H, Factor D (fun x => P.eval x) H := by
  induction D generalizing P with
  | zero =>
    rw [mul_zero] at h
    have e : P.coeff 0 = 1 := h ▸ (show P.coeff P.natDegree = 1 from m)
    rw [eq_C_of_natDegree_eq_zero h,e,map_one]
    refine ⟨fun _ => 1,?_⟩
    constructor <;> intros <;> simp; exact continuous_const
  | succ D ih =>
    have hd : P.degree ≠ 0 := (degree_pos_of_ne_zero_of_nonunit m.ne_zero (by
      intro hu;have a := m.eq_one_of_isUnit hu;rw [a,natDegree_one] at h;omega)).ne'
    obtain ⟨z,hz⟩ : ∃ z : ℂ, aeval z P = 0 := IsAlgClosed.exists_aeval_eq_zero _ P hd
    have hi : z.im ≠ 0 := by
      intro t
      have e : z = algebraMap ℝ ℂ z.re := by apply Complex.ext <;> simp [t]
      rw [e,aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      exact (pos _).ne' (by simpa using hz)
    let F : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    obtain ⟨Q,hQ⟩ : F ∣ P := P.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi
    have fm : F.Monic := by unfold F;monicity <;> norm_num
    have fd : F.natDegree = 2 := by unfold F;compute_degree <;> norm_num
    have fe (x) : F.eval x = (x-z.re)^2+z.im^2 := by
      simp [F,Complex.sq_norm,Complex.normSq_apply];ring
    rw [hQ] at h m pos ⊢
    have qm := fm.of_mul_monic_left m
    rw [natDegree_mul fm.ne_zero qm.ne_zero,fd] at h
    have qp (x) : 0 < Q.eval x := by
      have y := pos x
      rw [eval_mul,fe] at y
      exact pos_of_mul_pos_right y (by positivity)
    obtain ⟨J,hJ⟩ := ih qm (by omega) qp
    have a := factorMul (focalFactor z.re z.im hi) hJ
    rw [Nat.add_comm 1 D] at a
    simp only [eval_mul,fe]
    exact ⟨_,a⟩
end
end CS122
#print axioms CS122.outerFactor
