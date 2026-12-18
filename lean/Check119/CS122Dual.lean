import Check119.CS122Polar
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial

def side (D : ℕ) (s : ℝ) (H : ℝ[X]) (j : Bool) (x : V) :=
  polar D s H (if j then x.swap else x)

def Feature (A : I → E) (R : V → ℝ) (w : I → V) (l : I → ℝ) (F : V → ℝ) :=
  present A (fun r => l r * F (w r)) ∧
    ∀ x, (F x)^2 ≤ R x * energy (fun r => l r * F (w r))

omit [DecidableEq P] in
theorem lowerVia [Nontrivial P] {A : I → E} {L U : ℝ} (lo : Lower P A L) (hi : Upper P A U)
    {D : ℕ} {w : I → V} {l : I → ℝ} {R F G : V → ℝ}
    (trace : (∑ r, (l r)^2 * R (w r)) = (D:ℝ)+1)
    (f : Feature A R w l F) (g : Feature A R w l G)
    (fx : amp D ≤ F (1,0)) (gy : amp D ≤ G (0,1))
    (rx : R (1,0)=1) (ry : R (0,1)=1)
    (cover : ∀ x, F x ^ 2 ≤ R x ∨ G x ^ 2 ≤ R x) :
    L^2 * (amp D)^2 ≤ U^2 * ((D:ℝ)+1) := by
  have a := (pow_le_pow_left₀ (ampPos D).le fx 2).trans (f.2 _)
  have b := (pow_le_pow_left₀ (ampPos D).le gy 2).trans (g.2 _)
  rw [rx,one_mul] at a
  rw [ry,one_mul] at b
  refine ((mul_le_mul_of_nonneg_left (le_min a b) (sq_nonneg L)).trans
    (obstruction lo hi f.1 g.1)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg U))
  rw [← trace,wedge]
  refine sum_le_sum fun i _ => ?_
  rcases cover (w i) with p|p
  · exact (min_le_left _ _).trans (by rw [mul_pow];exact mul_le_mul_of_nonneg_left p (sq_nonneg _))
  exact (min_le_right _ _).trans (by rw [mul_pow];exact mul_le_mul_of_nonneg_left p (sq_nonneg _))

omit [DecidableEq P] in
theorem c0 [Nontrivial P] {A : I → E} {L U : ℝ} (lo : Lower P A L) (hi : Upper P A U)
    {D : ℕ} (hd : 0 < D) {w : I → V} {l : I → ℝ} {R : V → ℝ}
    (trace : (∑ r, (l r)^2 * R (w r)) = (D:ℝ)+1)
    (cr : Continuous R) (pr : ∀ x, x ≠ 0 → 0 < R x)
    (hr : ∀ (c:ℝ) x, R (c • x) = c^(2*D) * R x)
    (rx : R (1,0)=1) (ry : R (0,1)=1)
    (mx : ∀ x y, R x = 1 → R y = 1 → |det x y| ≤ 1)
    (data : ∀ j : Bool, ∃ H : ℝ[X], H.Monic ∧ H.natDegree = 2*D ∧
      ∀ x, H.eval x = R (if j then (1,x) else (x,1)))
    (img : ∀ j s, 0 < s → ∀ H : ℝ[X], H.natDegree ≤ D → Feature A R w l (side D s H j)) :
    L^2 * (amp D)^2 ≤ U^2 * ((D:ℝ)+1) := by
  have fac (j : Bool) : ∃ H, Factor D (fun x => R (if j then (1,x) else (x,1))) H := by
    obtain ⟨p,m,n,q⟩ := data j
    simp_rw [← q]
    exact outerFactor m n (by intro x;rw [q]; apply pr;cases j <;> simp)
  obtain ⟨H,h⟩ := fac false
  obtain ⟨J,j⟩ := fac true
  simp only [Bool.false_eq_true,if_false,if_true] at h j
  obtain ⟨s,hs,e⟩ := balance (R:=R) hd h j cr hr
  have high := balancedHigh (R:=R) h j (axes hd pr hr mx) hs e
  have high' := high.trans_eq e
  have ht := inv_pos.mpr hs
  refine lowerVia lo hi trace (img false s hs _ (shapeDeg D (H s)))
    (img true s⁻¹ ht _ (shapeDeg D (J s⁻¹))) ?_ ?_ rx ry ?_
  · simpa only [side,Bool.false_eq_true,if_false,horizontal] using
      (show amp D ≤ polar D s (shape D (H s)) (1,0) by rw [horizontal];exact ampShape hd hs h high)
  · change amp D ≤ polar D s⁻¹ (shape D (J s⁻¹)) (1,0)
    rw [horizontal];exact ampShape hd ht j high'
  rintro ⟨x,y⟩
  rcases le_total |x| (s*|y|) with a|a
  · exact Or.inl (sector (R:=R) h hs hr a)
  have u : |y| ≤ s⁻¹*|x| := by rw [le_inv_mul_iff₀ hs];exact a
  exact Or.inr (sector (R:=fun z => R z.swap) j ht (fun c z => hr c z.swap) u)

end
end CS122
#print axioms CS122.lowerVia
#print axioms CS122.c0
