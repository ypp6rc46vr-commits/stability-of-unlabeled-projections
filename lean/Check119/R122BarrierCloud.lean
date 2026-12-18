import Check119.R122BarrierAxes
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Equiv Real
variable {P : Type} [Fintype P] [DecidableEq P] {a b : P} {u v : E}

def cloud (a b : P) (x : E) (j : P) := if j=a then x else if j=b then -x else 0
def input (X Y : P → E) (τ : Perm P) := ∑ j, ‖X j-Y (τ j)‖^2
def output (A : I → E) (X Y : P → E) (σ : I → Perm P) :=
  ∑ i, ∑ j, ⟪A i, X j - Y (σ i j)⟫^2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pairSum (d : a ≠ b) (x : E) (F : E → ℝ) (z : F 0 = 0) (neg : F (-x) = F x) :
    ∑ j, F (cloud a b x j) = 2 * F x := by
  have e (j : P) : F (cloud a b x j) = (if j=a then F x else 0) + (if j=b then F x else 0) := by
    by_cases u : j = a
    · simp [cloud,u,d]
    by_cases l : j = b
    · simp [cloud,l,d.symm,neg]
    simp [cloud,u,l,z]
  simp_rw [e,sum_add_distrib]
  simp [two_mul]

omit [FiniteDimensional ℝ E] in
theorem eight (d : a ≠ b) (p : ‖u‖ = 1) (q : ‖v‖ = 1) (τ : Perm P) :
    input (cloud a b (u+v)) (cloud a b (u-v)) τ = 8 := by
  have k : ⟪u+v,u-v⟫ = 0 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm v u,p,q];ring
  have o (i j) : ⟪cloud a b (u+v) i,cloud a b (u-v) j⟫ = 0 := by
    unfold cloud
    split_ifs <;> simp only [k,inner_neg_left,inner_neg_right,inner_zero_left,inner_zero_right,neg_zero]
  have g (x : E) : ∑ i, ‖cloud a b x i‖^2 = 2*‖x‖^2 :=
    pairSum d x (fun z => ‖z‖^2) (by simp) (by simp)
  unfold input
  simp only [norm_sub_sq_real,o,mul_zero,sub_zero,sum_add_distrib]
  rw [Equiv.sum_comp τ (fun j => ‖cloud a b (u-v) j‖^2),g,g,norm_add_sq_real,norm_sub_sq_real,p,q]
  ring

omit [FiniteDimensional ℝ E] in
theorem testRow (d : a ≠ b) (u v x : E) :
    (∑ j, ⟪x,cloud a b (u+v) j - cloud a b (u-v) j⟫^2) = 8*⟪x,v⟫^2 ∧
    (∑ j, ⟪x,cloud a b (u+v) j - cloud a b (u-v) (swap a b j)⟫^2) = 8*⟪x,u⟫^2 := by
  have sum (y : E) : ∑ j, ⟪x,cloud a b y j⟫^2 = 2*⟪x,y⟫^2 :=
    pairSum d y (fun z => ⟪x,z⟫^2) (by simp) (by simp)
  have same (y z : E) (j) : cloud a b y j - cloud a b z j = cloud a b (y-z) j := by
    unfold cloud;split_ifs <;> abel
  have flip (y : E) (j) : cloud a b y (swap a b j) = cloud a b (-y) j := by
    by_cases s : j=a
    · simp [s,cloud,d.symm]
    by_cases t : j=b
    · simp [t,cloud,d.symm]
    simp [swap_apply_of_ne_of_ne s t,cloud,s,t]
  simp only [flip,same,sum,inner_sub_right,inner_add_right,inner_neg_right]
  constructor <;> ring

omit [FiniteDimensional ℝ E] in
theorem witness (d : a ≠ b) {A : I → E} {J : Finset I} (h : Pair A J u v) :
    ∃ σ : I → Perm P, output A (cloud a b (u+v)) (cloud a b (u-v)) σ = 8*loss A J u := by
  classical
  refine ⟨fun i => if i ∈ J ∨ ⟪A i,u⟫ = 0 then swap a b else 1,?_⟩
  rw [output,loss,mul_sum,← sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ J)]
  · rw [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun i hi => by simp only [hi,true_or,if_true];exact (testRow d u v _).2
  intro i _ nz
  by_contra hi
  apply nz
  by_cases k : ⟪A i,u⟫ = 0
  · rw [if_pos (.inr k),(testRow d u v _).2,k];simp
  have t := (h.2.2 i hi).resolve_left k
  rw [if_neg (not_or.mpr ⟨hi,k⟩)]
  simpa [t] using (testRow d u v (A i)).1
end
end R122Barrier
#print axioms R122Barrier.pairSum
#print axioms R122Barrier.eight
#print axioms R122Barrier.testRow
#print axioms R122Barrier.witness
