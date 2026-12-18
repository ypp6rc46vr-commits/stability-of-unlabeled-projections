import Check119.CS122Balance
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial
def gain (D : ℕ) (H : ℝ → ℝ[X]) (s : ℝ) := (H s).coeff 0 / (s/2)^D

theorem balance {D : ℕ} (hD : 0 < D) {R : V → ℝ} {H J : ℝ → ℝ[X]}
    (h : Factor D (fun x => R (x,1)) H) (j : Factor D (fun x => R (1,x)) J)
    (cr : Continuous R) (hr : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x) :
    ∃ s, 0 < s ∧ gain D H s = gain D J s⁻¹ := by
  have jg := growth (R:=fun x => R x.swap) j (cr.comp continuous_swap) (fun c x => hr c x.swap)
  obtain ⟨u,pu,hu,lu⟩ := smallEnd hD h.cont h.pos jg
  obtain ⟨v,pv,hv,lv⟩ := smallEnd hD j.cont j.pos (growth h cr hr)
  let F (s:ℝ) := (J s⁻¹).coeff 0 / (s⁻¹)^D - (H s).coeff 0 / s^D
  have uv : u ≤ v⁻¹ := hu.trans ((one_le_inv₀ pv).mpr hv)
  have cont : ContinuousOn F (Set.Icc u v⁻¹) := by
    have nz (x : ℝ) (hx : x ∈ Set.Icc u v⁻¹) := (pu.trans_le hx.1).ne'
    have inv : ContinuousOn (fun x => x⁻¹) (Set.Icc u v⁻¹) := continuousOn_id.inv₀ nz
    exact ((j.cont.comp_continuousOn inv).div (inv.pow D) (fun x hx => pow_ne_zero _ (inv_ne_zero (nz x hx)))).sub
      (h.cont.continuousOn.div (continuousOn_id.pow D) (fun x hx => pow_ne_zero _ (nz x hx)))
  have br : (0:ℝ) ∈ Set.Icc (F u) (F v⁻¹) := by
    unfold F;rw [inv_inv];exact ⟨sub_nonpos.mpr lu,sub_nonneg.mpr lv⟩
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc uv cont br
  refine ⟨s,pu.trans_le hs.1,?_⟩
  unfold gain
  simp only [div_pow,div_div_eq_mul_div,mul_div_right_comm,← sub_eq_zero.mp e]

theorem balancedHigh {D : ℕ} {R : V → ℝ} {H J : ℝ → ℝ[X]}
    (h : Factor D (fun x => R (x,1)) H) (j : Factor D (fun x => R (1,x)) J)
    (d : ∀ x y, det x y ^ (2*D) ≤ R x * R y) {s : ℝ}
    (hs : 0 < s) (e : gain D H s = gain D J s⁻¹) : alpha^D ≤ gain D H s := by
  have p := reciprocal h j d hs (inv_pos.mpr hs) (mul_inv_cancel₀ hs.ne')
  apply le_of_sq_le_sq _ (div_nonneg (h.pos s hs.le).le (by positivity))
  change (alpha ^ D) ^ 2 ≤ (gain D H s)^2
  rw [← pow_mul,Nat.mul_comm D 2,sq]
  nth_rw 2 [e]
  unfold gain
  rw [div_mul_div_comm,← mul_pow,show s/2*(s⁻¹/2)=(1/2:ℝ)^2 by field_simp,
    ← pow_mul,le_div_iff₀ (by positivity),← mul_pow,mul_one_div]
  exact p

end
end CS122
#print axioms CS122.balance
#print axioms CS122.balancedHigh
