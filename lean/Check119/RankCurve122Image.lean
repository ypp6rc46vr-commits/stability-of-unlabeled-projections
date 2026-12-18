import Check119.RankCurve122Rank
namespace RankCurve122
noncomputable section
open Module
variable {Q R P Z : Type} [AddCommGroup Q] [Module ℝ Q] 
  [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

open CS122
variable {I : Type}

theorem detZero {x y : V} (n : x ≠ 0) (d : det x y = 0) : ∃ c : ℝ, y = c • x := by
  unfold det at d
  by_cases h : x.1=0
  · have a : x.2 ≠ 0 := fun p => n (Prod.ext h p)
    rw [h,zero_mul,zero_sub,neg_eq_zero] at d
    refine ⟨y.2/x.2,?_⟩
    ext <;> simp [h,(mul_eq_zero.mp d).resolve_left a,a]
  refine ⟨y.1/x.1,?_⟩
  ext <;> simp [h]
  field_simp
  linarith

theorem effective {d : ℕ} (hd : 0 < d) (ev : V → R →ₗ[ℝ] ℝ)
    (hom : ∀ (c:ℝ) x t, ev (c • x) t = c^d * ev x t)
    (w : I → V) (l : I → ℝ) (dim : 2 ≤ finrank ℝ R)
    (inj : Function.Injective (fun t i => l i * ev (w i) t)) :
    ∃ i j, l i ≠ 0 ∧ l j ≠ 0 ∧ det (w i) (w j) ≠ 0 := by
  have nt : Nontrivial R := Module.nontrivial_of_finrank_pos (R:=ℝ) (M:=R) (by omega)
  obtain ⟨t,p⟩ := exists_ne (0:R)
  have a := Function.ne_iff.mp (inj.ne p)
  obtain ⟨i,e⟩ := a
  simp only [map_zero,mul_zero] at e
  have ni := left_ne_zero_of_mul e
  have nw : w i ≠ 0 := by
    intro z
    have k := hom 0 0 t
    rw [zero_smul,zero_pow hd.ne',zero_mul] at k
    rw [z,k,mul_zero] at e
    exact e rfl
  obtain ⟨u,nu,z⟩ := smallRange (ev (w i)) (by rw [finrank_self];omega)
  obtain ⟨j,r⟩ := Function.ne_iff.mp (inj.ne nu)
  simp only [map_zero,mul_zero] at r
  refine ⟨i,j,ni,left_ne_zero_of_mul r,?_⟩
  intro h
  obtain ⟨c,k⟩ := detZero nw h
  rw [k,hom,z,mul_zero,mul_zero] at r
  exact r rfl

theorem residual {d : ℕ} (hd : 0 < d) (ev : V → R →ₗ[ℝ] ℝ)
    (hom : ∀ (c:ℝ) x t, ev (c • x) t = c^d * ev x t)
    (w : I → V) (l : I → ℝ) (dim : 2 ≤ finrank ℝ R)
    (B : Q →ₗ[ℝ] (R →ₗ[ℝ] P)) (mulInj : ∀ q, q ≠ 0 → Function.Injective (B q))
    (A₀ E : P →ₗ[ℝ] (I → ℝ)) (qev : V → Q → ℝ)
    (base : ∀ q t i, A₀ (B q t) i = l i * (qev (w i) q * ev (w i) t))
    (ann : ∃ q, q ≠ 0 ∧ ∀ t, E (B q t) = 0)
    (inj : Function.Injective (A₀+E)) :
    ∃ g : I → ℝ, (∃ i j, g i ≠ 0 ∧ g j ≠ 0 ∧ det (w i) (w j) ≠ 0) ∧
      ∀ t, (fun i => g i * ev (w i) t) ∈ LinearMap.range (A₀+E) := by
  obtain ⟨q,n,k⟩ := ann
  let g (i) := l i * qev (w i) q
  have e (t) : (A₀+E) (B q t) = fun i => g i * ev (w i) t := by
    rw [LinearMap.add_apply,k,add_zero];ext i;rw [base,← mul_assoc]
  refine ⟨g,effective hd ev hom w g dim ?_,fun t => ⟨_,e t⟩⟩
  intro t v he
  exact mulInj q n (inj ((e t).trans (he.trans (e v).symm)))

end
end RankCurve122
#print axioms RankCurve122.detZero
#print axioms RankCurve122.effective
#print axioms RankCurve122.residual
