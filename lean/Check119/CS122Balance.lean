import Check119.CS122Reciprocal
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial
theorem growth {D : ℕ} {R : V → ℝ} {H : ℝ → ℝ[X]}
    (h : Factor D (fun x => R (x,1)) H) (cr : Continuous R)
    (hr : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → (H t).coeff 0 ≤ t^D*B := by
  let T : Set V := Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  have tc : IsCompact T := isCompact_Icc.prod isCompact_Icc
  obtain ⟨y,_,hy⟩ := tc.exists_isMaxOn ⟨(0,0),by norm_num [T]⟩ cr.continuousOn
  let B := √(R y)+1
  have hb : 0 < B := by unfold B; positivity
  have by2 : R y ≤ B^2 := by
    unfold B
    rcases le_total (R y) 0 with t|t
    · exact t.trans (sq_nonneg _)
    nlinarith [Real.sq_sqrt t,Real.sqrt_nonneg (R y)]
  refine ⟨B,hb,?_⟩
  intro t ht
  have pt : 0 < t := by linarith
  let a := t^D*B
  have pa : 0 < a := by unfold a; positivity
  have bx (z : ℂ) (hz : ‖z‖=1) : ‖aeval z (H t)‖ ≤ ‖(a:ℂ)‖ := by
    have ex := Complex.abs_re_le_norm z
    rw [hz] at ex
    have mem : (z.re,t⁻¹) ∈ T := ⟨abs_le.mp ex,inv_nonneg.mpr pt.le,inv_le_one_of_one_le₀ ht⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have e : (t*z.re,(1:ℝ)) = t • (z.re,t⁻¹) := by ext <;> simp [pt.ne']
    rw [h.bd t pt.le z hz,e,hr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    unfold a
    rw [mul_pow,← pow_mul,Nat.mul_comm D 2]
    exact mul_le_mul_of_nonneg_left ((hy mem).trans by2) (by positivity)
  have z := compareDisk (H t).differentiable_aeval (differentiable_const (a:ℂ))
    (fun _ _ => by exact_mod_cast pa.ne') bx
  rwa [edgeNorm _ (h.pos _ pt.le),Complex.norm_real,Real.norm_eq_abs,abs_of_pos pa] at z

theorem smallEnd {D : ℕ} (hD : 0 < D) {f g : ℝ → ℝ} (fc : Continuous f)
    (fp : ∀ s, 0 ≤ s → 0 < f s)
    (gg : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → g t ≤ t^D*B) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ g s⁻¹ / (s⁻¹)^D ≤ f s / s^D := by
  obtain ⟨B,b,gb⟩ := gg
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (show (Set.Icc (0:ℝ) 1).Nonempty from
    ⟨0,le_rfl,zero_le_one⟩) fc.continuousOn
  let s := min 1 (f x/B)
  have ps : 0 < s := lt_min one_pos (div_pos (fp _ hx.1) b)
  have us : s ≤ 1 := min_le_left _ _
  refine ⟨s,ps,us,le_trans (b:=B) ?_ ?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact gb _ (one_le_inv₀ ps |>.mpr us)
  rw [le_div_iff₀ (by positivity),mul_comm]
  have r : s^D ≤ s := pow_le_of_le_one ps.le us hD.ne'
  have k := (le_div_iff₀ b).mp (show s ≤ f x / B from min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right r b.le).trans (k.trans (m (show s ∈ Set.Icc (0:ℝ) 1 from ⟨ps.le,us⟩)))

end
end CS122
#print axioms CS122.growth
#print axioms CS122.smallEnd
