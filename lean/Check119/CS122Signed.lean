import Check119.R122BarrierMain
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

theorem correlation (ab : a ≠ b) (x y : E) (τ : Perm P) :
    (∑ j, ⟪cloud a b x j,cloud a b y (τ j)⟫) ≤ 2*|⟪x,y⟫| := by
  have one (j) : ⟪x,cloud a b y j⟫ ≤ |⟪x,y⟫| ∧ -⟪x,cloud a b y j⟫ ≤ |⟪x,y⟫| := by
    unfold cloud
    split_ifs <;> try simp only [inner_neg_right,inner_zero_right,neg_neg,neg_zero]
    all_goals exact ⟨by first | apply le_abs_self | apply neg_le_abs | apply abs_nonneg,
        by first | apply le_abs_self | apply neg_le_abs | apply abs_nonneg⟩
  have e (j) : ⟪cloud a b x j,cloud a b y (τ j)⟫ ≤
      (if j=a then |⟪x,y⟫| else 0) + (if j=b then |⟪x,y⟫| else 0) := by
    by_cases h : j=a
    · subst j;simpa [cloud,ab] using (one (τ a)).1
    by_cases k : j=b
    · subst j;simpa [cloud,ab.symm,inner_neg_left] using (one (τ b)).2
    simp [cloud,h,k]
  exact (sum_le_sum (s:=univ) (fun j _ => e j)).trans_eq (by simp [sum_add_distrib,two_mul])

theorem lowerPair (ab : a ≠ b) (p q : E) (τ : Perm P) :
    8 * min (‖p‖^2) (‖q‖^2) ≤ input (cloud a b (p+q)) (cloud a b (p-q)) τ := by
  have g (x : E) : ∑ i, ‖cloud a b x i‖^2 = 2*‖x‖^2 :=
    pairSum ab x (fun z => ‖z‖^2) (by simp) (by simp)
  have k := correlation ab (p+q) (p-q) τ
  have eq : ⟪p+q,p-q⟫ = ‖p‖^2 - ‖q‖^2 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm q p]; ring
  rw [eq] at k
  unfold input
  simp only [norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [Equiv.sum_comp τ (fun i => ‖cloud a b (p-q) i‖^2),g,g,norm_add_sq_real,norm_sub_sq_real]
  rcases le_total (‖p‖^2) (‖q‖^2) with h|h
  · rw [min_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at k
    linarith
  rw [min_eq_right h]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at k
  linarith

theorem attain (ab : a ≠ b) (p q : E) :
    ∃ τ : Perm P, input (cloud a b (p+q)) (cloud a b (p-q)) τ = 8 * min (‖p‖^2) (‖q‖^2) := by
  have g (x : E) : ∑ i, ‖cloud a b x i‖^2 = 2*‖x‖^2 :=
    pairSum ab x (fun z => ‖z‖^2) (by simp) (by simp)
  have same (y z : E) (j) : cloud a b y j - cloud a b z j = cloud a b (y-z) j := by
    unfold cloud;split_ifs <;> abel
  have flip (y : E) (j) : cloud a b y (swap a b j) = cloud a b (-y) j := by
    by_cases s : j=a
    · simp [s,cloud,ab.symm]
    by_cases t : j=b
    · simp [t,cloud,ab.symm]
    simp [swap_apply_of_ne_of_ne s t,cloud,s,t]
  have e (z : E) : 2*‖z+z‖^2 = 8*‖z‖^2 := by
    rw [norm_add_sq_real,real_inner_self_eq_norm_sq];ring
  rcases le_total (‖p‖^2) (‖q‖^2) with h|h
  · refine ⟨swap a b,?_⟩
    simp only [input,flip,same,g,min_eq_left h,show p+q- -(p-q)=p+p by abel,e]
  refine ⟨1,?_⟩
  simp only [input,Perm.one_apply,same,g,min_eq_right h,show p+q-(p-q)=q+q by abel,e]

end
end CS122
#print axioms CS122.correlation
#print axioms CS122.lowerPair
#print axioms CS122.attain
