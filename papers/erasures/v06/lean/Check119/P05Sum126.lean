import Check119.ScanArc119
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
namespace P05Sum126

theorem side {S : Finset ℕ} (D : ℕ) (f : ℕ → ℕ) (x : ℕ → ℝ)
    (inside : ∀ i ∈ S, f i ∈ Icc 1 D)
    (inj : Set.InjOn f S)
    (bound : ∀ i ∈ S, x i ≤ 1/(f i : ℝ)) :
    ∑ i ∈ S, x i ≤ (harmonic D : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ ∑ i ∈ S, (f i : ℝ)⁻¹ := sum_le_sum (fun i hi => by simpa only [one_div] using bound i hi)
    _ = ∑ t ∈ S.image f, (t : ℝ)⁻¹ := (sum_image (f := fun t : ℕ => (t : ℝ)⁻¹) inj).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact image_subset_iff.mpr inside

theorem item (d e h : ℝ) (q : ℕ)
    (pos : 0 < d) (hp : 0 < h) (hq : 0 < q)
    (lo : 0 ≤ e) (hi : e ≤ h) (sep : 0 < e → h * q ≤ d-e) :
    Real.log (d/(d-e)) ≤ 1/(q:ℝ) := by
  rcases lo.eq_or_lt with rfl | p
  · rw [sub_zero, div_self pos.ne',Real.log_one]
    positivity
  exact ScanArc119.harmonic _ _ _ _ hp (by exact_mod_cast hq) lo hi (sep p)

theorem finite (D j : ℕ) (hj : j ≤ D) (d e : ℕ → ℝ) (h : ℝ) (hp : 0 < h)
    (data : ∀ i ≤ D, i ≠ j → 0 < d i ∧ 0 ≤ e i ∧ e i ≤ h ∧
      (0 < e i → h * |(i:ℝ) - (j:ℝ)| ≤ d i - e i)) :
    ∑ i ∈ (range (D+1)).erase j, Real.log (d i / (d i - e i)) ≤
      2 * (1 + Real.log (D : ℝ)) := by
  let S := (range (D+1)).erase j
  let x := fun i => Real.log (d i / (d i - e i))
  have mem (i : ℕ) (hi : i ∈ S) : i ≤ D ∧ i ≠ j := by
    simp only [S,mem_erase,mem_range] at hi
    omega
  have left : ∑ i ∈ S.filter (fun i => i < j), x i ≤ (harmonic D : ℝ) := by
    apply side D (fun i => j-i)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi k hk eq
      have u := (mem_filter.mp hi).2
      have v := (mem_filter.mp hk).2
      change j-i = j-k at eq
      omega
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,r⟩ := mem i a
    obtain ⟨p,u,v,w⟩ := data i c r
    apply item _ _ _ _ p hp (by omega) u v
    intro q
    rw [Nat.cast_sub b.le,←neg_sub,←abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast b.le : (i:ℝ) ≤ j))]
    exact w q
  have right : ∑ i ∈ S.filter (fun i => ¬i < j), x i ≤ (harmonic D : ℝ) := by
    apply side D (fun i => i-j)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      have g := mem i a
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi k hk eq
      have u := (mem_filter.mp hi).2
      have v := (mem_filter.mp hk).2
      change i-j = k-j at eq
      omega
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,r⟩ := mem i a
    obtain ⟨p,u,v,w⟩ := data i c r
    apply item _ _ _ _ p hp (by omega) u v
    intro q
    have z : j ≤ i := by omega
    rw [Nat.cast_sub z,←abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast z : (j:ℝ) ≤ i))]
    exact w q
  have total := add_le_add left right
  rw [sum_filter_add_sum_filter_not] at total
  exact total.trans ((add_le_add (harmonic_le_one_add_log D) (harmonic_le_one_add_log D)).trans_eq (two_mul _).symm)

end P05Sum126
