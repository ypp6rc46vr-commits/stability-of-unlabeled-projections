import Check119.R122BarrierCircle
namespace R122Barrier
noncomputable section
open Finset Real

def angle (z : ℂ) := if z.arg < 0 then z.arg + π else z.arg

theorem angleRange (z : ℂ) : 0 ≤ angle z ∧ angle z ≤ π := by
  unfold angle;split <;> constructor <;> linarith [z.arg_le_pi,z.neg_pi_lt_arg]

theorem sine (z : ℂ) (a b : ℝ) (h : b = 0 ∨ b = 1) :
    |sin (z.arg-a)| ≤ |angle z + b*π - a| := by
  have t (x) : |sin (x+π-a)| = |sin (x-a)| := by
    rw [show x+π-a=x-a+π by ring,sin_add_pi,abs_neg]
  have e : |sin (angle z + b*π - a)| = |sin (z.arg-a)| := by
    rcases h with h|h <;> rw [h] <;> simp only [zero_mul,one_mul,add_zero,t] <;>
      unfold angle <;> split <;> simp [t]
  exact e.symm.trans_le abs_sin_le_abs

theorem cluster {I : Type} (T : Finset I) (z : I → ℂ) (r N : ℕ)
    (size : N < 2*T.card) (p : r < T.card) :
    ∃ (J : Finset I) (a : ℝ), J ⊆ T ∧ J.card = r+1 ∧
      ∀ j ∈ J, N * |sin ((z j).arg - a)| ≤ (r:ℝ) * π := by
  classical
  letI : NeZero T.card := ⟨by omega⟩
  let u := (T.equivFin).symm
  let f := fun i => angle (z (u i))
  let e := (Tuple.sort f).trans u
  let g := fun i => angle (z (e i))
  have mono : Monotone g := Tuple.monotone_sort f
  obtain ⟨i,a,b⟩ := shortArc g mono (fun _ => angleRange _) ⟨r,p⟩
  let shift := fun j : Fin (r+1) => (⟨j.val,Nat.lt_of_lt_of_le j.isLt p⟩ : Fin T.card)
  let pick := fun j => (e (i+shift j)).val
  have inj : Function.Injective pick := by
    intro x y eq
    have k : shift x = shift y := add_left_cancel (e.injective (Subtype.ext eq))
    exact Fin.ext (congrArg (@Fin.val T.card) k)
  refine ⟨univ.image pick,a,?_,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (e _).property
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  have le : (N:ℝ) ≤ 2*T.card := by exact_mod_cast size.le
  have s := sine (z (pick j)) a (wrap i (shift j)) (by unfold wrap;split <;> simp)
  refine le_trans ?_ (b (shift j) (show j.val ≤ r by omega))
  exact mul_le_mul le s (abs_nonneg _) (by positivity)
end
end R122Barrier
#print axioms R122Barrier.angleRange
#print axioms R122Barrier.sine
#print axioms R122Barrier.cluster
