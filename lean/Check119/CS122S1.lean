import Check119.CS122Power
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

theorem schaef {D : ℕ} (hD : 0 < D) (W : V → ℝ) (cont : Continuous W)
    (pos : ∀ x, x ≠ 0 → 0 < W x)
    (hom : ∀ c x, W (c • x) = c ^ (2 * D) * W x) :
    ∃ x y : V, W x = 1 ∧ W y = 1 ∧ W (x+y) ≤ 2^D ∧ W (x-y) ≤ 2^D := by
  obtain ⟨a,b,ha,hb,q⟩ := bisect hD W cont pos hom
  rcases le_total (W (a+b)) (2^D) with t|t
  · exact ⟨a,b,ha,hb,t,q ▸ t⟩
  let c := unitScale (W (a+b)) (2*D)
  have r : c^(2*D)*W (a+b)=1 := scale _ _ (lt_of_lt_of_le (by positivity) t) (by omega)
  have p := mul_le_mul_of_nonneg_left t (show 0 ≤ c^(2*D) by rw [pow_mul]; positivity)
  rw [r] at p
  have k : c^(2*D)*((2:ℝ)^(2*D)*1) ≤ 2^D := by
    rw [mul_one, show (2:ℝ)^(2*D)=2^D * 2^D by rw [two_mul,pow_add],← mul_assoc]
    exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (2:ℝ)^D)).trans_eq (one_mul _)
  refine ⟨c • (a+b),c • (a-b),by rw [hom,r],by rw [hom,← q,r],?_,?_⟩
  · rw [← smul_add,show a+b+(a-b) = (2:ℝ) • a by rw [two_smul];abel,hom,hom,ha]
    exact k
  rw [← smul_sub,show a+b-(a-b) = (2:ℝ) • b by rw [two_smul];abel,hom,hom,hb]
  exact k

omit [DecidableEq P] in
theorem s1 [Nontrivial P] {A : I → E} {L U : ℝ} (lo : Lower P A L) (hi : Upper P A U)
    {D : ℕ} (hD : 0 < D) (w : I → V) (l : I → ℝ)
    {i j : I} (hiw : l i ≠ 0) (hjw : l j ≠ 0) (h : det (w i) (w j) ≠ 0)
    (img : ∀ x, present A (pureVec D w l x)) :
    L^2 * 2^(D-1) ≤ U^2 := by
  have cont : Continuous (fun x => energy (pureVec D w l x)) := by unfold energy pureVec dp;fun_prop
  obtain ⟨a,b,ha,hb,s,t⟩ := schaef hD _ cont (powerPos D w l hiw hjw h) (powerHom D w l)
  have p := obstruction lo hi (img a) (img b)
  rw [ha,hb,min_self,mul_one] at p
  refine (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (2:ℝ)^(D-1))).trans ?_
  rw [mul_assoc]
  apply mul_le_of_le_one_right (sq_nonneg U)
  have k := (overlap D w l a b).trans (add_le_add s t)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^D*2)
  have e : (2:ℝ)^(2*D) = 2^D * (2*2^(D-1)) := by
    rw [two_mul,pow_add,← pow_succ',Nat.sub_add_cancel hD]
  rw [e] at k
  linarith

end
end CS122
#print axioms CS122.schaef
#print axioms CS122.s1
