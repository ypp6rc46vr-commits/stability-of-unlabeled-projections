import Check119.CS122Two
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

def good (f : I → ℝ) (t : ℝ) := univ.filter (fun i => f i ^ 2 ≤ t)
def enough (f : I → ℝ) (D : ℕ) (a : ℝ) :=
  (8*D) * (good f (8*D*a)).card + Fintype.card I ≥ (4*D) * Fintype.card I

theorem halfGrid (D : ℕ) (f g : I → ℝ) :
    enough f D (wedge f g) ∨ enough g D (wedge f g) := by
  classical
  let a := wedge f g
  let t := (8:ℝ)*D*a
  let F := good f t
  let G := good g t
  let B := (F ∪ G)ᶜ
  have c : Fintype.card I ≤ F.card + G.card + B.card := by
    have u : (F ∪ G).card + B.card = Fintype.card I := card_add_card_compl _
    linarith [card_union_le F G]
  have n (i) : 0 ≤ min (f i ^ 2) (g i ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have nn : 0 ≤ a := sum_nonneg fun i _ => n i
  have b (i) (hi : i ∈ B) : t < min (f i ^ 2) (g i ^ 2) := by
    simp [B,F,G,good] at hi
    exact lt_min hi.1 hi.2
  have k : 8*D*B.card ≤ Fintype.card I := by
    rcases B.eq_empty_or_nonempty with e|e
    · simp [e]
    have p : (B.card:ℝ)*t < a := calc
      _ = ∑ _i ∈ B,t := by simp
      _ < ∑ i ∈ B,min (f i ^ 2) (g i ^ 2) := sum_lt_sum_of_nonempty e b
      _ ≤ a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => n i)
    have pa := lt_of_le_of_lt (show 0 ≤ (B.card:ℝ)*t by unfold t;positivity) p
    have r : (8:ℝ)*D*B.card < 1 := by
      apply lt_of_mul_lt_mul_right _ pa.le
      unfold t at p;linarith
    have q : 8*D*B.card < 1 := by exact_mod_cast r
    omega
  change (8*D)*F.card + Fintype.card I ≥ _ ∨ (8*D)*G.card + Fintype.card I ≥ _
  by_contra! h
  linarith [Nat.mul_le_mul_left (8*D) c]

theorem gridLength {m D : ℝ} (d : 0 < D) (b : 8*D^2 ≤ m) :
    1/2-3/(8*D) ≤ 1/2-1/(8*D)-2*D/m := by
  have p := lt_of_lt_of_le (by positivity) b
  field_simp
  linarith

theorem s4reduce {A : I → E} {D : ℕ} {L : ℝ} (l : L^2 ≤ 1)
    (iso : ∀ p, (∑ i, ⟪A i,p⟫^2) = ‖p‖^2)
    (remez : ∀ p a, 0 ≤ a → enough (fun i => ⟪A i,p⟫) D a → L^2 * ‖p‖^2 ≤ a) :
    Lower (Fin 2) A L := by
  refine twoLower iso ?_ l
  intro p q
  have n : 0 ≤ wedge (fun i => ⟪A i,p⟫) (fun i => ⟪A i,q⟫) :=
    sum_nonneg fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)
  rcases halfGrid D (fun i => ⟪A i,p⟫) (fun i => ⟪A i,q⟫) with a|a
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg L)).trans (remez p _ n a)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg L)).trans (remez q _ n a)

end
end CS122
#print axioms CS122.halfGrid
#print axioms CS122.gridLength
#print axioms CS122.s4reduce
