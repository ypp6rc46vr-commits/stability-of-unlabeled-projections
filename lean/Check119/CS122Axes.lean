import Check119.CS122Select
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

open Polynomial

def mix (a b x : V) := x.1 • a + x.2 • b
def coords (a b x : V) : V := (det x b / det a b,det a x / det a b)

theorem fromCoords {a b : V} (n : det a b ≠ 0) (x : V) : mix a b (coords a b x) = x := by
  ext <;> simp [mix,coords] <;> field_simp <;> unfold det <;> ring

theorem toCoords {a b : V} (n : det a b ≠ 0) (x : V) : coords a b (mix a b x) = x := by
  ext <;> simp [coords,mix] <;> field_simp <;> simp [det] <;> ring

theorem maxCoords {a b : V} {R : V → ℝ} (n : det a b ≠ 0)
    (max : ∀ x y, R x=1 → R y=1 → |det x y| ≤ |det a b|) :
    ∀ x y, R (mix a b x)=1 → R (mix a b y)=1 → |det x y| ≤ 1 := by
  intro x y hx hy
  have k := max _ _ hx hy
  have d : det (mix a b x) (mix a b y) = det x y * det a b := by simp [mix,det];ring
  rw [d,abs_mul] at k
  exact le_of_mul_le_mul_right (k.trans_eq (one_mul _).symm) (abs_pos.mpr n)

def Lines (n : ℕ) (F : V → ℝ) : Prop := ∀ a b, ∃ H : ℝ[X], H.natDegree ≤ n ∧
  H.coeff n = F a ∧ ∀ t : ℝ, H.eval t = F (t • a+b)

theorem linesKernel (D : ℕ) (p : Fin (D+1) → V → ℝ) (lin : ∀ i, Lines D (p i)) :
    Lines (2*D) (fun x => ∑ i,p i x ^ 2) := by
  intro a b
  choose H deg c ev using fun i => lin i a b
  refine ⟨∑ i,H i * H i,?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (deg j) (deg j))
  · rw [finset_sum_coeff,two_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_mul_add_eq_of_natDegree_le (deg i) (deg i),c,sq]
  intro t
  rw [eval_finset_sum]
  exact sum_congr rfl fun i _ => by rw [eval_mul,ev,sq]

theorem linesAxis {n : ℕ} {R : V → ℝ} (lin : Lines n R) {a b : V} (ra : R a=1) (rb : R b=1) :
    ∀ j : Bool, ∃ H : ℝ[X], H.Monic ∧ H.natDegree = n ∧ ∀ x : ℝ,
      H.eval x = R (mix a b (if j then (1,x) else (x,1))) := by
  have e (u v) (h : R u=1) : ∃ H : ℝ[X], H.Monic ∧ H.natDegree = n ∧ ∀ t : ℝ,
      H.eval t = R (t • u+v) := by
    obtain ⟨H,d,f,q⟩ := lin u v
    rw [h] at f
    exact ⟨H,monic_of_natDegree_le_of_coeff_eq_one n d f,
      natDegree_eq_of_le_of_coeff_ne_zero d (by rw [f];norm_num),q⟩
  intro j
  cases j
  · simpa [mix] using e a b ra
  simpa [mix,add_comm] using e b a rb

end
end CS122
#print axioms CS122.fromCoords
#print axioms CS122.toCoords
#print axioms CS122.maxCoords
#print axioms CS122.linesKernel
#print axioms CS122.linesAxis
