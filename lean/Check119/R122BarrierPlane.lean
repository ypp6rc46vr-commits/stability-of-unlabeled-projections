import Check119.R122BarrierDrop
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Submodule
def Plane (A : I → E) (T : Finset I) (s : ℝ) (u v : E) :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧
  (∀ i ∉ T, ⟪A i,u⟫ = 0 ∧ ⟪A i,v⟫ = 0) ∧
  (∑ i, (⟪A i,u⟫^2 + ⟪A i,v⟫^2)) ≤ 2*s^2

theorem base (A : I → E) (S : Finset I) (dim : finrank ℝ E = 2) {s : ℝ}
    (z : ∀ i ∉ S, A i = 0) (e : energy A ≤ 2*s^2) :
    ∃ u v, Plane A S s u v := by
  let b := stdOrthonormalBasis ℝ E
  let p : Fin (finrank ℝ E) := ⟨0,by omega⟩
  let q : Fin (finrank ℝ E) := ⟨1,by omega⟩
  have ne : p ≠ q := fun h => by have a : (0:ℕ)=1 := congrArg Fin.val h;omega
  refine ⟨b p,b q,b.orthonormal.1 _,b.orthonormal.1 _,b.orthonormal.2 ne,
    fun i h => by simp [z i h],?_⟩
  rw [sum_add_distrib]
  apply le_trans _ e
  rw [← parseval]
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun k => ∑ i, ⟪A i,b k⟫^2)
    (subset_univ ({p,q} : Finset _)) (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  simpa [ne] using a

theorem plane (A : I → E) (S : Finset I) (k N : ℕ) (dim : finrank ℝ E = k+2)
    (size : S.card = k+N) {s : ℝ} (z : ∀ i ∉ S, A i = 0)
    (e : energy A ≤ (finrank ℝ E:ℝ)*s^2) :
    ∃ T : Finset I, T.card = N ∧ ∃ u v, Plane A T s u v := by
  classical
  induction k generalizing E S with
  | zero =>
    exact ⟨S,by simpa using size,base A S dim z (by simpa [dim] using e)⟩
  | succ k ih =>
    obtain ⟨K,i,hi,d,h,b⟩ := chooseCut S A (card_pos.mp (by omega)) (by omega) e z
    have zero (j) (hj : j ∉ S.erase i) : cut K A j = 0 := by
      by_cases p : j = i
      · exact p.symm ▸ h
      exact (show K.orthogonalProjection (A j) = 0 from by rw [z j (fun q => hj (mem_erase.mpr ⟨p,q⟩)),map_zero])
    have c : (finrank ℝ K:ℝ) = (finrank ℝ E:ℝ) - 1 := by
      rw [←d,Nat.cast_add,Nat.cast_one];ring
    obtain ⟨T,t,u,v,a,l,m,w,r⟩ := ih (cut K A) (S.erase i) (by omega)
      (by rw [card_erase_of_mem hi];omega) zero (by rw [c];exact b)
    refine ⟨T,t,u.val,v.val,a,l,m,fun j hj => ?_,?_⟩
    · simpa only [cut,inner_orthogonalProjection_eq_of_mem_right] using w j hj
    simpa only [cut,inner_orthogonalProjection_eq_of_mem_right] using r

end
end R122Barrier
#print axioms R122Barrier.base
#print axioms R122Barrier.plane
