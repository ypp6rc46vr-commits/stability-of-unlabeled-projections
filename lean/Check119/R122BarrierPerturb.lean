import Check119.R122BarrierRepair
namespace R122Barrier
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open Equiv Real
variable {P : Type} [Fintype P] [Nontrivial P]
  {A : I → E} {J : Finset I} {u v : E} {d r : ℕ}

def crash (P : Type) [Fintype P] (B : I → E) :=
  ∃ X Y : P → E, (∀ τ : Perm P, input X Y τ = 8) ∧
  ∃ σ : I → Perm P, ∀ i j, ⟪B i,X j⟫ = ⟪B i,Y (σ i j)⟫

omit [FiniteDimensional ℝ E] in
theorem collapse (p : Pair A J u v) (zero : ∀ i ∈ J, ⟪A i,u⟫ = 0) : crash P A := by
  classical
  obtain ⟨a,b,h⟩ := exists_pair_ne P
  obtain ⟨σ,t⟩ := witness h p
  have e : loss A J u = 0 := sum_eq_zero fun i hi => by rw [zero i hi];norm_num
  rw [e,mul_zero,output] at t
  refine ⟨_,_,eight h p.1 p.2.1,σ,fun i j => ?_⟩
  have s := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp t i (mem_univ _)
  have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp s j (mem_univ _)
  rwa [inner_sub_right,sq_eq_zero_iff,sub_eq_zero] at z

omit [FiniteDimensional ℝ E] in
theorem patch (p : Pair A J u v) (Y : I → E) (ort : ∀ i, ⟪Y i,u⟫ = 0)
    {k : ℝ} (cost : ∀ i, ‖A i-Y i‖^2 ≤ k*⟪A i,u⟫^2) :
    ∃ B : I → E, (∀ i ∉ J, B i = A i) ∧ (∀ i ∈ J, B i = Y i) ∧
      crash P B ∧ energy (A-B) ≤ k * loss A J u := by
  classical
  let B := fun i => if i ∈ J then Y i else A i
  have same (i) (h : i ∉ J) : B i = A i := if_neg h
  have changed (i) (h : i ∈ J) : B i = Y i := if_pos h
  refine ⟨B,same,changed,?_,?_⟩
  · apply collapse (J:=J) (u:=u) (v:=v) ⟨p.1,p.2.1,fun i h => by rw [same i h];exact p.2.2 i h⟩
    intro i hi;rw [changed i hi,ort]
  rw [energy,loss,mul_sum,← sum_subset (subset_univ J) (by intro i _ hi;simp [same i hi])]
  exact sum_le_sum fun i hi => by simpa [changed i hi] using cost i

theorem perturb (dim : finrank ℝ E = d) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (lt : r < d) (m : Fintype.card I = 2*d-2+r)
    {s : ℝ} (e : energy A ≤ (d:ℝ)*s^2) :
    ∃ (B : I → E) (J : Finset I), J.card = r+1 ∧ (∀ i ∉ J, B i = A i) ∧ crash P B ∧
      (d+r:ℝ)^3 * energy (A-B) ≤ 8*π^2*s^2*r^3 := by
  obtain ⟨J,u,v,q,p,h⟩ := axes A d r dim hd hr lt m s e
  obtain ⟨B,b,_,c,t⟩ := patch (P:=P) p (fun i => eraseAxis u (A i)) (fun i => (eraseOrthogonal p.1 _).1)
    (k:=1) (fun i => by rw [one_mul];exact (eraseOrthogonal p.1 _).2.le)
  rw [one_mul] at t
  exact ⟨B,J,q,b,c,(mul_le_mul_of_nonneg_left t (by positivity)).trans h⟩

theorem perturbUnit (dim : finrank ℝ E = d) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (lt : r < d) (m : Fintype.card I = 2*d-2+r)
    {s : ℝ} (e : energy A ≤ (d:ℝ)*s^2) (unit : ∀ i, ‖A i‖ = 1) :
    ∃ (B : I → E) (J : Finset I), J.card = r+1 ∧ (∀ i ∉ J, B i = A i) ∧
      (∀ i, ‖B i‖ = 1) ∧ crash P B ∧
      (d+r:ℝ)^3 * energy (A-B) ≤ 16*π^2*s^2*r^3 := by
  obtain ⟨J,u,v,q,p,h⟩ := axes A d r dim hd hr lt m s e
  choose Y a b c using fun i => nearby (by omega : 2 ≤ finrank ℝ E) p.1 (unit i)
  obtain ⟨B,z,f,g,t⟩ := patch (P:=P) p Y b c
  refine ⟨B,J,q,z,fun i => ?_,g,?_⟩
  · by_cases l : i ∈ J
    · rw [f i l,a]
    rw [z i l,unit]
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ (d+r:ℝ)^3 by positivity)]

end
end R122Barrier
#print axioms R122Barrier.collapse
#print axioms R122Barrier.patch
#print axioms R122Barrier.perturb
#print axioms R122Barrier.perturbUnit
