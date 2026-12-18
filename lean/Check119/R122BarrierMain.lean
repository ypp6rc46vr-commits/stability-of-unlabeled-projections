import Check119.R122BarrierSort
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Real
variable {n d r : ℕ} {L U s : ℝ} {A : I → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem positiveCost (X Y : Fin n → E) :
    0 ≤ bestCost X Y := by
  obtain ⟨τ,e⟩ := (minInput X Y).1
  rw [←e,input]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℝ E] in
theorem sortedCost (X Y : Fin n → E) :
    0 ≤ sortCost A X Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem universal (dim : finrank ℝ E = d) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (m : Fintype.card I = 2*d-2+r) (hn : 2 ≤ n)
    (e : energy A = (d:ℝ)*s^2)
    (lo : ∀ X Y : Fin n → E, L * √(bestCost X Y) ≤ √(sortCost A X Y))
    (hi : ∀ X Y : Fin n → E, √(sortCost A X Y) ≤ U * √(bestCost X Y))
    (p : 0 ≤ L) :
    s^2 ≤ U^2 ∧ (d+r:ℝ)^3*L^2 ≤ 8*π^2*s^2*r^3 ∧
    (0 < L → (d+r:ℝ)^3 ≤ 8*π^2*(U/L)^2*r^3) := by
  haveI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun h => by
    have : (0:ℕ)=1 := congrArg Fin.val h;omega⟩⟩
  have low : Lower (Fin n) A L := by
    apply (sortLower _ _).mpr
    intro X Y
    have b := pow_le_pow_left₀ (by positivity) (lo X Y) 2
    rwa [mul_pow,sq_sqrt (positiveCost X Y),sq_sqrt (sortedCost X Y)] at b
  have high : Upper (Fin n) A U := by
    apply (sortUpper _ _).mpr
    intro X Y
    have b := pow_le_pow_left₀ (by positivity) (hi X Y) 2
    rwa [mul_pow,sq_sqrt (positiveCost X Y),sq_sqrt (sortedCost X Y)] at b
  refine ⟨?_,barrier dim hd hr m e.le low,distortion dim hd hr m low high⟩
  have b := scaleHigh high
  rw [e,dim] at b
  exact le_of_mul_le_mul_left b (by exact_mod_cast (by omega : 0 < d))
end
end R122Barrier
#print axioms R122Barrier.positiveCost
#print axioms R122Barrier.sortedCost
#print axioms R122Barrier.universal
