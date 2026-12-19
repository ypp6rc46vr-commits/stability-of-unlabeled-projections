import Check119.Windows122
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
namespace Windows122
open Finset
-- Reorient each ordered bin index so all component indices are monotone.
theorem bins {I : Type} [Fintype I] {J : Type} [LinearOrder J] [Fintype J]
    (a : I → J → ℕ) (M : I → ℕ) (mono : ∀ i,Monotone (a i))
    (bound : ∀ i j,a i j≤M i) (r : ℕ)
    (capacity : ∀ j,(univ.filter (fun k => ∀ i,a i j=a i k)).card≤r) :
    Fintype.card J≤((∑ i,M i)+1)*r := by
  let b j := ∑ i,a i j
  have eq (j k : J) (jk : j≤k) (e : b j=b k) (i : I) : a i j=a i k := by
    by_contra h
    exact absurd e (ne_of_lt (sum_lt_sum (fun x _ => mono x jk) ⟨i,mem_univ _,lt_of_le_of_ne (mono i jk) h⟩))
  let s := range ((∑ i,M i)+1)
  have t := sum_card_fiberwise_eq_card_filter univ s b
  rw [filter_true_of_mem (fun j _ => mem_range.mpr
    (Nat.lt_succ_of_le (sum_le_sum (fun i _ => bound i j)))),card_univ] at t
  have h (n : ℕ) : (univ.filter (fun j => b j=n)).card≤r := by
    by_cases z : ∃ j,b j=n
    · obtain ⟨j,rfl⟩ := z
      apply le_trans _ (capacity j)
      apply card_le_card
      intro k hk
      obtain ⟨m,w⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨m,?_⟩
      rcases le_total j k with jk|jk
      · exact eq j k jk w.symm
      exact fun i => (eq k j jk w i).symm
    simp [show ∀ j,b j≠n by simpa using z]
  rw [← t]
  simpa [s] using sum_le_sum (s:=s) (fun n _ => h n)

theorem slope (a b c x y : ℝ) (p : a≠0) (nz : x≠0) :
    (b*x+c*y)/(a*x) = b/a+(c/a)*(y/x) := by field_simp

theorem window (x h B K R L : ℝ) (p : 0<B) (r : 0<R) (l : 0<L)
    (g : K=B*L)
    (close : x≤1/(R*L)*(1/(4*B))*(2*h)) : x≤2*h/(4*R*K) := by
  apply close.trans
  rw [g];exact le_of_eq (by field_simp)

theorem singular (U u v w : ℝ) (hu : 1≤U*u) (hv : U*v=1)
    (hw : 0≤U*w) (f : 3/4≤(U*w)^2) :
    1/2≤U*u ∧ 1/2≤U*v ∧ 1/2≤U*w := by
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith

theorem ratio (r d : ℕ) (hd : 2≤d) (hr : r≤d) (m : ℕ) (h : m≤2*d-1+r) :
    m-d+2≤6*(d-1) := by omega

theorem normalization (d B C t : ℝ) (r : ℕ) (p : 0≤B) (c : 1≤C)
    (u : 1≤t) (bound : d≤2400*r*(C*B*t)^r*B^2) :
    d≤(4800*C*B)^(r+2)*t^r := by
  have e : (r:ℝ)≤(2:ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have h : 2400*(r:ℝ)≤(4800:ℝ)^r*(4800*C)^2 := by
    have a := e.trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ)≤4800 by norm_num) r)
    rw [mul_comm 2400]
    exact mul_le_mul a (by nlinarith) (by norm_num) (by positivity)
  apply bound.trans
  calc
    _ ≤ ((4800:ℝ)^r*(4800*C)^2)*(C*B*t)^r*B^2 := by gcongr
    _ = _ := by simp only [mul_pow,pow_add];ring
end Windows122
