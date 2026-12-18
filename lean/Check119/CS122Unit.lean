import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Check119.CS122Image
namespace CS122
noncomputable section
open Finset Equiv Real R122Barrier
open scoped RealInnerProductSpace
variable {E I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype P] [DecidableEq P] {a b : P}

abbrev V := ℝ × ℝ

def unitScale (r : ℝ) (k : ℕ) := r ^ (-(k:ℝ)⁻¹)

theorem scale (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    unitScale r k ^ k * r = 1 := by
  have h : (k:ℝ) ≠ 0 := by positivity
  rw [unitScale,← Real.rpow_mul_natCast hr.le,neg_mul,inv_mul_cancel₀ h,Real.rpow_neg_one,
    inv_mul_cancel₀ hr.ne']

theorem bisect {D : ℕ} (hD : 0 < D) (W : V → ℝ) (cont : Continuous W)
    (pos : ∀ x, x ≠ 0 → 0 < W x)
    (hom : ∀ c x, W (c • x) = c ^ (2 * D) * W x) :
    ∃ x y : V, W x = 1 ∧ W y = 1 ∧ W (x+y) = W (x-y) := by
  let path (t : ℝ) : V := (t,1-|t|)
  have hp : Continuous path := by unfold path; fun_prop
  have pn (t) : 0 < W (path t) := by
    apply pos
    simp [path,Prod.ext_iff]; rintro rfl; norm_num
  let b (t) := unitScale (W (path t)) (2*D) • path t
  have hb : Continuous b := by
    unfold b unitScale
    exact ((cont.comp hp).rpow_const (fun t => Or.inl (pn t).ne')).smul hp
  have one (t) : W (b t) = 1 := by rw [show b t = _ from rfl,hom,scale _ _ (pn t) (by omega)]
  have neg : W (-path 1) = W (path 1) := by
    simpa [pow_mul] using hom (-1) (path 1)
  have ne : b (-1) = -b 1 := by
    have eq : path (-1) = -path 1 := by ext <;> norm_num [path]
    unfold b;rw [eq,neg,smul_neg]
  have zero : W 0 = 0 := by simpa [zero_pow (by omega : 2*D ≠ 0)] using hom 0 0
  let F (t) := W (b 1 + b t) - W (b 1 - b t)
  have fc : Continuous F := (cont.comp (continuous_const.add hb)).sub
    (cont.comp (continuous_const.sub hb))
  have br : (0:ℝ) ∈ Set.Icc (F (-1)) (F 1) := by
    unfold F
    rw [ne,sub_neg_eq_add,add_neg_cancel,sub_self,zero,← two_smul ℝ (b 1),hom,one]
    constructor <;> simp [show (0:ℝ) ≤ 2 ^ (2*D) by positivity]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) fc.continuousOn br
  exact ⟨_,_,one 1,one t,sub_eq_zero.mp ht⟩

end
end CS122
#print axioms CS122.scale
#print axioms CS122.bisect
