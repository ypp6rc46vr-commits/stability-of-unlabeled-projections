import Check119.CS122Quad
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

def focus (x v : ℝ) := √(x^2+v^2)
def major (s u v : ℝ) := (focus (s+u) v+focus (s-u) v)/2
def minor (s u v : ℝ) := (focus (s+u) v-focus (s-u) v)/2
def width (s u v : ℝ) := √((major s u v)^2-s^2)
def left (s u v : ℝ) := (major s u v + width s u v)/2
def right (s u v : ℝ) := (major s u v - width s u v)/2

theorem focusData {s u v : ℝ} (hv : v ≠ 0) (hs : 0 ≤ s) :
    let p := left s u v
    let q := right s u v
    let b := minor s u v
    4*p*q=s^2 ∧ (p+q)*b=s*u ∧ b^2+(p-q)^2=u^2+v^2 ∧ q < p ∧ 0 ≤ q ∧ |b| < p+q := by
  have f (x) : (focus x v)^2=x^2+v^2 := Real.sq_sqrt (by positivity)
  have g (x) : x < focus x v ∧ 0 < focus x v := by
    have hn : 0 ≤ focus x v := Real.sqrt_nonneg _
    constructor <;> nlinarith [sq_pos_of_ne_zero hv,f x]
  have h : s < major s u v := by unfold major;linarith [(g (s+u)).1,(g (s-u)).1]
  have hz : 0 < major s u v ^ 2 - s^2 := by nlinarith
  have k : 0 < width s u v := Real.sqrt_pos.2 hz
  have w : width s u v ^ 2 = major s u v ^ 2 - s^2 := Real.sq_sqrt hz.le
  dsimp only [left,right]
  refine ⟨by linarith,?_,?_,by linarith,by nlinarith,?_⟩
  · unfold major minor
    linear_combination (f (s+u) - f (s-u))/4
  · unfold major minor at *
    linear_combination w + (f (s+u)+f (s-u))/2
  unfold major minor
  rw [abs_lt]
  constructor <;> linarith [(g (s+u)).2,(g (s-u)).2]

end
end CS122
#print axioms CS122.focusData
