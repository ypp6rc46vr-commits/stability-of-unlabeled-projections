import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Check119.CS122Focus
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}
open Polynomial
structure Factor (D : ℕ) (W : ℝ → ℝ) (H : ℝ → ℝ[X]) : Prop where
  deg : ∀ s, 0 ≤ s → (H s).natDegree ≤ 2*D
  cont : Continuous (fun s => (H s).coeff 0)
  pos : ∀ s, 0 ≤ s → 0 < (H s).coeff 0
  front : ∀ s, 0 ≤ s → (H s).coeff 0 * (H s).coeff (2*D) = (s/2)^(2*D)
  disk : ∀ s, 0 ≤ s → ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z (H s) ≠ 0
  bd : ∀ s, 0 ≤ s → ∀ z : ℂ, ‖z‖ = 1 → ‖aeval z (H s)‖^2 = W (s*z.re)

def focal (u v s : ℝ) : ℝ[X] := C (left s u v) - C (minor s u v)*X + C (right s u v)*X^2

theorem focalEval (u v s : ℝ) (z : ℂ) :
    aeval z (focal u v s) = quad (left s u v) (minor s u v) (right s u v) z := by
  simp [focal,quad]

theorem focalFactor (u v : ℝ) (hv : v ≠ 0) :
    Factor 1 (fun x => (x-u)^2+v^2) (focal u v) := by
  have a (s) : (focal u v s).coeff 0 = left s u v := by simp [focal]
  have b (s) : (focal u v s).coeff 2 = right s u v := by
    simp [focal,coeff_C_mul,coeff_X_pow]
  constructor
  · intro s _;unfold focal;compute_degree
  · simp only [a]; unfold left width major focus;fun_prop
  · intro s hs
    obtain ⟨_,_,_,p,q,_⟩ := focusData (u:=u) hv hs
    rw [a];linarith
  · intro s hs;rw [a,mul_one,b];linarith [(focusData (u:=u) hv hs).1]
  · intro s hs z hz
    obtain ⟨_,_,_,p,q,t⟩ := focusData (u:=u) hv hs
    rw [focalEval];exact quadNonzero p q t _ hz
  intro s hs z hz
  obtain ⟨f,g,k,_⟩ := focusData (u:=u) hv hs
  rw [focalEval];exact quadCircle f g k _ hz

theorem factorMul {D F : ℕ} {W V : ℝ → ℝ} {H J : ℝ → ℝ[X]}
    (h : Factor D W H) (j : Factor F V J) :
    Factor (D+F) (fun x => W x * V x) (fun s => H s * J s) := by
  constructor
  · intro s hs;rw [mul_add]
    exact natDegree_mul_le.trans (Nat.add_le_add (h.deg s hs) (j.deg s hs))
  · simp only [mul_coeff_zero];exact h.cont.mul j.cont
  · intro s hs; rw [mul_coeff_zero]; exact mul_pos (h.pos s hs) (j.pos s hs)
  · intro s hs
    rw [mul_coeff_zero,mul_add,coeff_mul_add_eq_of_natDegree_le (h.deg s hs) (j.deg s hs),
      mul_mul_mul_comm,h.front s hs,j.front s hs,pow_add]
  · intro s hs z hz;rw [map_mul];exact mul_ne_zero (h.disk s hs z hz) (j.disk s hs z hz)
  intro s hs z hz
  rw [map_mul,norm_mul,mul_pow,h.bd s hs z hz,j.bd s hs z hz]

end
end CS122
#print axioms CS122.focalEval
#print axioms CS122.focalFactor
#print axioms CS122.factorMul
