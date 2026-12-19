import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Angle122
open Finset

theorem turn (B b s h n a e : ℝ) (_hh : 0<h) (hs : 0≤s) (hn : 0≤n)
    (ha : 0≤a) (hb : b≤B) (column : h ≤ n*b*s) (apply : n*(B*a)≤e) :
    h*a ≤ s*e := by
  calc
    h*a ≤ n*b*s*a := mul_le_mul_of_nonneg_right column ha
    _ ≤ n*B*s*a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hn) hs) ha
    _ = s*(n*(B*a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left apply hs

theorem segment (x y K : ℝ) (hK : 0<K) ( _h : x≤y) (u : ℝ) (_hx : x≤u) (hy : u≤y) :
    1 / max K y ≤ 1 / max K u := by
  exact one_div_le_one_div_of_le (lt_of_lt_of_le hK (le_max_left _ _)) (max_le_max le_rfl hy)

-- No independence of edge weights and Z.
theorem weighted {α : Type} (S : Finset α) (w x y : α → ℝ) (hw : ∀i∈S, 0≤w i) :
    (∑ i∈S, w i*x i*y i)^2 ≤ (∑ i∈S, w i*(x i)^2)*(∑ i∈S, w i*(y i)^2) := by
  let A := ∑ i∈S, w i*(x i)^2
  let B := ∑ i∈S, w i*x i*y i
  let C := ∑ i∈S, w i*(y i)^2
  have hp (a b : ℝ) : 0 ≤ a^2*A+2*a*b*B+b^2*C := by
    dsimp [A,B,C]
    simp only [mul_sum, ←sum_add_distrib]
    apply sum_nonneg
    intro i hi
    convert mul_nonneg (hw i hi) (sq_nonneg (a*x i+b*y i)) using 1
    ring
  change B^2 ≤ A*C
  have hA : 0≤A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rcases hA.eq_or_lt with h|h
  · have hC : 0≤C := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    have p := hp (-(C+1)) B
    rw [←h] at p ⊢
    nlinarith [mul_nonneg hC (sq_nonneg B)]
  · apply le_of_mul_le_mul_left _ h
    nlinarith [hp B (-A)]

theorem count {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (bad : α → ℝ) (freq : β → ℝ) (map : α → β) (v : β → ℝ)
    (bound : ∀ i∈S, map i∈T)
    (h : ∀ j∈T, ∑ i∈S with map i=j, bad i ≤ freq j*v j)
    : ∑ i∈S, bad i ≤ ∑ j∈T, freq j*v j := by
  rw [←sum_fiberwise_of_maps_to bound bad]
  exact sum_le_sum h

theorem theta (q r : ℝ) (h : r<q) (hr : 1≤r) :
    let p := (q-r)/(q-1)
    0<p ∧ p≤1 ∧ p+q*(1-p)=r := by
  have hq : 0<q-1 := by linarith
  dsimp
  refine ⟨div_pos (by linarith) hq,(div_le_iff₀ hq).mpr (by linarith),?_⟩
  field_simp
  ring

theorem exponent (p r a g : ℝ) (ha : r*a=p) (hg : g*(p+2)=1) :
    g*(2+a*r)=1 := by rw [mul_comm a,ha,add_comm,hg]

end Angle122
