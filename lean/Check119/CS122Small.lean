import Check119.CS122S1
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

variable [DecidableEq I]
def isolate (D : ℕ) (w : I → V) (l : I → ℝ) (s : Finset I) (a b i : I) :=
  l i * ((∏ j ∈ s.erase a, det (w i) (w j)) * det (w i) (w b) ^ (D - (s.card - 1)))

variable {D : ℕ} {w : I → V} {l : I → ℝ} {s : Finset I} {u v : I}

theorem isolatePos (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (nz : ∀ i ∈ s, l i ≠ 0) (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → det (w i) (w j) ≠ 0) :
    0 < energy (isolate D w l s u v) := by
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨u,mem_univ _,sq_pos_of_ne_zero ?_⟩
  refine mul_ne_zero (nz _ hu) (mul_ne_zero (prod_ne_zero_iff.mpr ?_)
    (pow_ne_zero _ (sep _ hu _ hv huv)))
  intro j hj
  exact sep _ hu _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm

omit [Fintype I] in
theorem isolateVanish {i j : I} (hj : j ∈ s) (h : det (w i) (w j) = 0) (hne : j ≠ u) :
    isolate D w l s u v i = 0 := by
  unfold isolate
  rw [prod_eq_zero (mem_erase.mpr ⟨hne,hj⟩) h,zero_mul,mul_zero]

theorem noOverlap (huv : u ≠ v)
    (cover : ∀ i, l i ≠ 0 → w i ≠ 0 → ∃ j ∈ s, det (w i) (w j) = 0)
    (hn : s.Nonempty) :
    wedge (isolate D w l s u v) (isolate D w l s v u) = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases z : l i = 0
  · simp [isolate,z]
  have ex : ∃ j ∈ s, det (w i) (w j) = 0 := by
    by_cases hw : w i = 0
    · obtain ⟨j,hj⟩ := hn
      exact ⟨j,hj,by simp [det,hw]⟩
    exact cover _ z hw
  obtain ⟨j,hj,h⟩ := ex
  rcases ne_or_eq j u with ne|rfl
  · rw [isolateVanish hj h ne,zero_pow (by decide : 2 ≠ 0),min_eq_left (sq_nonneg _)]
  rw [isolateVanish hj h huv,zero_pow (by decide : 2 ≠ 0),min_eq_right (sq_nonneg _)]

omit [DecidableEq P] in
theorem fewDirections [Nontrivial P] {A : I → E} {L U : ℝ} (lo : Lower P A L) (hi : Upper P A U)
    (size : s.card ≤ D+1) (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (nz : ∀ i ∈ s, l i ≠ 0) (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → det (w i) (w j) ≠ 0)
    (cover : ∀ i, l i ≠ 0 → w i ≠ 0 → ∃ j ∈ s, det (w i) (w j) = 0)
    (img : ∀ (t : Finset I) (j : I) (k : ℕ), t.card+k=D →
      present A (fun i => l i * ((∏ r ∈ t, det (w i) (w r)) * det (w i) (w j)^k))) :
    L = 0 := by
  have yes (i j) (h : i ∈ s) : present A (isolate D w l s i j) :=
    img (s.erase i) j _ (by rw [card_erase_of_mem h];omega)
  have k := obstruction lo hi (yes u v hu) (yes v u hv)
  rw [noOverlap huv cover ⟨u,hu⟩,mul_zero] at k
  by_contra hl
  exact (mul_pos (sq_pos_of_ne_zero hl) (lt_min (isolatePos hu hv huv nz sep)
    (isolatePos hv hu huv.symm nz sep))).not_ge k

end
end CS122
#print axioms CS122.isolatePos
#print axioms CS122.isolateVanish
#print axioms CS122.noOverlap
#print axioms CS122.fewDirections
