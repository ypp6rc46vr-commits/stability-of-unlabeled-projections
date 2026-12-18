import Check119.CS122Grid
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Metric
variable {D : ℕ} {R : V → ℝ}

theorem compactLayer (hd : 0 < D) (cr : Continuous R) (pr : ∀ x, x ≠ 0 → 0 < R x)
    (hr : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x) :
    IsCompact {x | R x = 1} := by
  have ne : (sphere (0:V) 1).Nonempty := ⟨(1,0),by simp [Prod.norm_def]⟩
  obtain ⟨x,t,m⟩ := (isCompact_sphere 0 1).exists_isMinOn ne cr.continuousOn
  have p := pr x (by intro h;simp [h] at t)
  rw [isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_eq cr continuous_const, isBounded_iff_forall_norm_le.mpr ⟨max 1 (R x)⁻¹,?_⟩⟩
  intro y hy
  rcases le_total ‖y‖ 1 with a|a
  · exact a.trans (le_max_left _ _)
  have b : 0 < ‖y‖ := by linarith
  have e : ‖y‖⁻¹ • y ∈ sphere (0:V) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b),
      inv_mul_cancel₀ b.ne']
  have h : R x ≤ R (‖y‖⁻¹ • y) := m e
  change R y = 1 at hy
  rw [hr,hy,mul_one,inv_pow] at h
  have k := (le_inv_comm₀ p (pow_pos b (2*D))).mp h
  have j := pow_le_pow_right₀ a (show 1 ≤ 2*D by omega)
  rw [pow_one] at j
  exact (j.trans k).trans (le_max_right _ _)

theorem peakAxes (hd : 0 < D) (cr : Continuous R) (pr : ∀ x, x ≠ 0 → 0 < R x)
    (hr : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x) :
    ∃ a b, R a=1 ∧ R b=1 ∧ det a b ≠ 0 ∧
      ∀ x y, R x=1 → R y=1 → |det x y| ≤ |det a b| := by
  let f (x : V) := unitScale (R x) (2*D) • x
  let S := {x | R x = 1}
  have unit (x) (hx : x ≠ 0) : f x ∈ S := by
    change R (unitScale (R x) (2*D) • x)=1
    rw [hr,scale _ _ (pr x hx) (by omega)]
  have u := unit (1,0) (by simp)
  have v := unit (0,1) (by simp)
  have s : IsCompact S := compactLayer hd cr pr hr
  have c : Continuous (fun z : V × V => |det z.1 z.2|) := by unfold det;fun_prop
  obtain ⟨⟨a,b⟩,⟨p,q⟩,k⟩ := (s.prod s).exists_isMaxOn ⟨(f (1,0),f (0,1)),u,v⟩ c.continuousOn
  refine ⟨a,b,p,q,?_,fun x y hx hy => k (show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)⟩
  have z (x : V) (n : x ≠ 0) : 0 < unitScale (R x) (2*D) :=
    Real.rpow_pos_of_pos (pr x n) _
  have h : 0 < det (f (1,0)) (f (0,1)) := by
    simpa [f,det] using mul_pos (z (1,0) (by simp)) (z (0,1) (by simp))
  exact abs_pos.mp ((abs_pos.mpr h.ne').trans_le (k (show (f (1,0),f (0,1)) ∈ S ×ˢ S from ⟨u,v⟩)))

end
end CS122
#print axioms CS122.compactLayer
#print axioms CS122.peakAxes
