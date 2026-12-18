import Check119.CS122Axes
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial
variable {D : ℕ} {A : I → E} {L U : ℝ}
def lincomb (p : Fin (D+1) → V → ℝ) (c : Fin (D+1) → ℝ) (x : V) :=
  ∑ j,p j x * c j

structure EvalBasis (A : I → E) (w : I → V) (l : I → ℝ) (p : Fin (D+1) → V → ℝ) : Prop where
  cont : ∀ i, Continuous (p i)
  hom : ∀ i (s:ℝ) x, p i (s • x) = s^D * p i x
  lin : ∀ i, Lines D (p i)
  nz : ∀ x, x ≠ 0 → ∃ i, p i x ≠ 0
  img : ∀ c, present A (fun i => l i * lincomb p c (w i))
  iso : ∀ c, energy (fun i => l i * lincomb p c (w i)) = ∑ j,c j^2
  spans : ∀ a b, det a b ≠ 0 → ∀ j s, 0 < s → ∀ H : ℝ[X], H.natDegree ≤ D →
    ∃ c, ∀ x, side D s H j (coords a b x) = lincomb p c x

omit [DecidableEq P] in
theorem fromBasis [Nontrivial P] (lo : Lower P A L) (hi : Upper P A U)
    (hd : 0 < D) {w : I → V} {l : I → ℝ} {p : Fin (D+1) → V → ℝ}
    (b : EvalBasis A w l p) :
    L^2 * (amp D)^2 ≤ U^2 * ((D:ℝ)+1) := by
  let R (x : V) := ∑ j,p j x ^ 2
  have cr : Continuous R := continuous_finset_sum _ fun i _ => (b.cont i).pow _
  have pr (x) (n : x ≠ 0) : 0 < R x := by
    obtain ⟨i,t⟩ := b.nz x n
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero t⟩
  have hr (s:ℝ) (x) : R (s • x) = s^(2*D) * R x := by
    unfold R;rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [b.hom,mul_pow,← pow_mul,Nat.mul_comm D 2]
  have tr : (∑ i,(l i)^2*R (w i)) = D+1 := by
    refine kernelTrace p w l fun j => ?_
    simpa [lincomb] using b.iso (fun k => if k=j then 1 else 0)
  obtain ⟨u,v,ru,rv,n,mx⟩ := peakAxes hd cr pr hr
  let R' (x : V) := R (mix u v x)
  let w' (i) := coords u v (w i)
  refine c0 (w:=w') (l:=l) (R:=R') lo hi hd ?_ ?_ ?_ ?_ ?_ ?_
    (maxCoords n mx) (linesAxis (linesKernel D p b.lin) ru rv) ?_
  · simpa only [R',w',fromCoords n] using tr
  · exact cr.comp (by unfold mix; fun_prop)
  · intro x nx;apply pr
    intro e
    apply nx
    rw [← toCoords n x,e];simp [coords,det]
  · intro s x
    unfold R'
    rw [← hr,show mix u v (s • x)= s • mix u v x by simp [mix,smul_add,mul_smul]]
  · simpa [R',mix] using ru
  · simpa [R',mix] using rv
  intro j s hs H d
  obtain ⟨c,e⟩ := b.spans u v n j s hs H d
  unfold Feature w'
  simp_rw [e]
  refine ⟨b.img c,fun x => ?_⟩
  have a := e (mix u v x)
  rw [toCoords n] at a
  rw [a]
  exact kernelEval p w l _ c (fun _ => rfl) (b.iso c) (mix u v x)

end
end CS122
#print axioms CS122.fromBasis
