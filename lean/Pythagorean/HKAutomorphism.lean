import Pythagorean.HKConjugate

/-!
# The dual lower factor is invariant under additive automorphisms
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {X : Type} [AddCommGroup X] [Fintype X]

theorem pull_mean (e : X ≃+ X) (f : X → ℂ) :
    cmean (fun x => f (e x)) = cmean f := by
  exact congrArg (· / (Fintype.card X : ℂ)) (e.toEquiv.sum_comp f)

theorem pull_moment (e : X ≃+ X) (d : ℕ) (f : X → ℂ) :
    moment d (fun x => f (e x)) = moment d f := by
  induction d generalizing f with
  | zero => rw [moment,pull_mean,moment]
  | succ n ih =>
    have he (y : X) : diff y (fun x => f (e x)) = fun x => diff (e y) f (e x) := by
      funext x
      rw [diff,diff,map_add]
    simp only [moment,he,ih,avg]
    exact congrArg (· / (Fintype.card X : ℝ)) (e.toEquiv.sum_comp
      (fun z => moment n (diff z f)))

variable {d : ℕ} {p q : S.Ph}

abbrev Sym (S : Scale) := (i : ℕ) → S.G i ≃+ S.G i

def pull (e : S.Sym) (p : S.Ph) : S.Ph := fun i x => p i (e i x)

theorem Lower.pullback (hp : Lower d p) (e : S.Sym) : Lower d (pull e p) := by
  intro f hf hn
  let g : S.Arr := fun i x => f i ((e i).symm x)
  have hg : Null d g := by simpa only [Null,g,pull_moment] using hn
  have hs := hp g (fun i x => hf _ _) hg
  have he (i : ℕ) : cmean ((f * val (pull e p)) i) = cmean ((g * val p) i) := by
    rw [← pull_mean (e i) ((g * val p) i)]
    apply congrArg cmean
    funext x
    simp only [g,pull,val,Pi.mul_apply,AddEquiv.symm_apply_apply]
  exact (show Tendsto _ _ _ from hs).congr' (Eventually.of_forall fun i => (he i).symm)

theorem lower_iff_pull (e : S.Sym) : Lower d (pull e p) ↔ Lower d p := by
  refine ⟨fun h => ?_,fun h => h.pullback e⟩
  have he : pull (fun i => (e i).symm) (pull e p) = p := by
    funext i x
    rw [pull,pull,AddEquiv.apply_symm_apply]
  exact he ▸ h.pullback (fun i => (e i).symm)

theorem lower_iff_equal (h : ∀ᶠ i in S.U, p i = q i) : Lower d p ↔ Lower d q := by
  have he (f : S.Arr) : Silent (f * val p) ↔ Silent (f * val q) := by
    apply tendsto_congr'
    filter_upwards [h] with i hi
    apply congrArg cmean
    funext x
    simp only [val,Pi.mul_apply,hi]
  exact ⟨fun hp f hf hn => (he f).mp (hp f hf hn),fun hq f hf hn => (he f).mpr (hq f hf hn)⟩

end Pythagorean.Cube.Scale

