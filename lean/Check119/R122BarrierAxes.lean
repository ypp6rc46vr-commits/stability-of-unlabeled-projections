import Check119.R122BarrierLight
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Real

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem vanish (A : I → E) (S : Finset I) (dim : S.card < finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i ∈ S, ⟪A i,v⟫ = 0 := by
  let F : E →ₗ[ℝ] S → ℝ := LinearMap.pi fun i => (innerSL ℝ (A i)).toLinearMap
  have n : ¬Function.Injective F := by
    intro h
    have k := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_pi,Fintype.card_coe] at k
    exact dim.not_ge k
  rw [injective_iff_map_eq_zero] at n
  push Not at n
  obtain ⟨v,z,h⟩ := n
  refine ⟨‖v‖⁻¹ • v,by simp [norm_smul,h],fun i hi => ?_⟩
  have eq : ⟪A i,v⟫ = 0 := congrFun z ⟨i,hi⟩
  rw [real_inner_smul_right,eq,mul_zero]

def Pair (A : I → E) (J : Finset I) (u v : E) :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ∀ i ∉ J, ⟪A i,u⟫ = 0 ∨ ⟪A i,v⟫ = 0
def loss (A : I → E) (J : Finset I) (u : E) := ∑ i ∈ J, ⟪A i,u⟫^2

theorem axes (A : I → E) (d r : ℕ) (dim : finrank ℝ E = d) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (lt : r < d) (m : Fintype.card I = 2*d-2+r)
    (s : ℝ) (e : energy A ≤ (d:ℝ)*s^2) :
    ∃ (J : Finset I) (u v : E), J.card = r+1 ∧ Pair A J u v ∧
      ((d+r:ℝ)^3 * loss A J u ≤ 8*π^2*s^2*r^3) := by
  classical
  let N := d+r
  obtain ⟨T,size,x,y,a,b,c,z,w⟩ := plane A univ (d-2) N (by omega)
    (by rw [card_univ];unfold N;omega) (by simp) (by rw [dim];exact e)
  let f := fun i => coord x y (A i)
  have u : ∑ i, ‖f i‖^2 ≤ 2*s^2 := by
    simpa only [f,Complex.sq_norm,Complex.normSq_apply,coord,← pow_two] using w
  obtain ⟨B,sub,k,small⟩ := many f T size (by unfold N;omega) u
  obtain ⟨J,t,hj,q,tiny⟩ := cluster B f r N k (by unfold N at *;omega)
  have sub' := hj.trans sub
  obtain ⟨v,unit,zero⟩ := vanish A (T \ J) (by rw [card_sdiff_of_subset sub'];unfold N at *;omega)
  refine ⟨J,normal x y t,v,q,⟨unitNormal t a b c,unit,fun i hi => ?_⟩,?_⟩
  · by_cases h : i ∈ T
    · exact .inr (zero i (mem_sdiff.mpr ⟨h,hi⟩))
    obtain ⟨zx,zy⟩ := z i h
    exact .inl (by simp [normal,inner_sub_right,real_inner_smul_right,zx,zy])
  have g := sum_le_sum (s:=J) fun i hi => clusterBound x y (A i) t s r N
    (small i (hj hi)) (tiny i hi)
  rw [← mul_sum,sum_const,q,nsmul_eq_mul] at g
  simp only [N,Nat.cast_add,Nat.cast_one] at g
  unfold loss
  have p : (r:ℝ)+1 ≤ 2*r := by exact_mod_cast (by omega : r+1 ≤ 2*r)
  linarith [mul_le_mul_of_nonneg_right p (show 0 ≤ 4*s^2*r^2*π^2 by positivity)]

end
end R122Barrier
#print axioms R122Barrier.vanish
#print axioms R122Barrier.axes
