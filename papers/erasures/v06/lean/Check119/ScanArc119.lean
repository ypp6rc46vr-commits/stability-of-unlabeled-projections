import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ScanArc119
noncomputable section
open Polynomial Polynomial.Chebyshev Real

-- Expressions for homogeneous binary forms restricted to the unit circle.
inductive Form : ℕ → (ℝ → ℝ) → Prop
| scalar (c : ℝ) : Form 0 (fun _ => c)
| linear (a b : ℝ) : Form 1 (fun t => a*cos t + b*sin t)
| mul {n m : ℕ} {p q : ℝ → ℝ} : Form n p → Form m q → Form (n+m) (fun t => p t * q t)
| add {n : ℕ} {p q : ℝ → ℝ} : Form n p → Form n q → Form n (fun t => p t + q t)

theorem pad {n : ℕ} {f : ℝ → ℝ} (p : Form n f) : Form (n+2) f := by
  have c : Form 1 cos := by simpa using Form.linear 1 0
  have s : Form 1 sin := by simpa using Form.linear 0 1
  have h := Form.mul p (Form.add (Form.mul s s) (Form.mul c c))
  simpa only [← sq, sin_sq_add_cos_sq, mul_one] using h

theorem shift (y z : ℝ) : Form 1 (fun t => sin (t-y)/z) := by
  convert Form.linear (-sin y/z) (cos y/z) using 1
  funext t
  rw [sin_sub];ring

theorem cheb {p : ℝ → ℝ} (hp : Form 1 p) (n : ℕ) :
    Form n (fun t => (T ℝ n).eval (p t)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa using Form.scalar 1
    | 1 => simpa using hp
    | k+2 =>
      have u := Form.mul (ih (k+1) (by omega)) hp
      have v := Form.mul (pad (ih k (by omega))) (Form.scalar (-1))
      have s := Form.add (Form.add u u) v
      convert s using 1
      funext t
      simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,T_add_two,eval_sub,eval_mul,eval_X]
      simp;ring

def witness (b y z : ℝ) (n : ℕ) (t : ℝ) :=
  sin (t-b) * (T ℝ n).eval (sin (t-y)/z)

theorem degree (b y z : ℝ) (n : ℕ) : Form (n+1) (witness b y z n) := by
  have u : Form 1 (fun t => sin (t-b)) := by simpa using shift b 1
  rw [Nat.add_comm]
  exact Form.mul u (cheb (shift y z) n)

theorem erase (b y z : ℝ) (n : ℕ) : witness b y z n b = 0 := by simp [witness]

theorem small (b y z t : ℝ) (n : ℕ) (h : |sin (t-y)/z| ≤ 1) :
    |witness b y z n t| ≤ 1 := by
  obtain ⟨u,_,e⟩ := Real.surjOn_cos (show sin (t-y)/z ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp h)
  rw [witness,abs_mul,← e,T_real_cos]
  simpa using mul_le_mul (abs_sin_le_one (t-b)) (abs_cos_le_one ((n:ℤ)*u))
    (abs_nonneg _) (by norm_num)

theorem peak (b y z t a : ℝ) (n : ℕ) (h : sin (t-y)/z = cosh a) :
    |sin (t-b)| * (exp (n*a)/2) ≤ |witness b y z n t| := by
  rw [witness,abs_mul,h,T_real_cosh]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  push_cast
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(n*a))]

theorem harmonic (d e h q : ℝ) (p : 0 < h) (n : 0 < q)
    (a : 0 ≤ e) (b : e ≤ h) (u : h*q ≤ d-e) :
    log (d/(d-e)) ≤ 1/q := by
  have g := (mul_pos p n).trans_le u
  have t : 0 < d := by linarith
  apply (Real.log_le_sub_one_of_pos (div_pos t g)).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right b n.le]
end
end ScanArc119
