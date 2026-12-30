import Pythagorean.Triangles

/-!
# Negligible events for the weighted law

Only indicator means of actual parameter events are used. No probability
measure on the parameter space of an ultralimit is introduced.
-/

noncomputable section

namespace Pythagorean

open Set Filter
open scoped Topology

variable {ι α : Type*} {u : ι → Weights} {F : Filter ι} {A B : Set Param}

def Rare (u : ι → Weights) (F : Filter ι) (A : Set Param) : Prop :=
  Tendsto (fun i => (u i).mean (A.indicator fun _ => (1:ℝ))) F (𝓝 0)

theorem Rare.dominates (h : Rare u F A) {f : Param → ℝ} {C : ℝ}
    (hf : ∀ p, |f p| ≤ C * A.indicator (fun _ => (1:ℝ)) p) :
    Tendsto (fun i => (u i).mean f) F (𝓝 0) := by
  have he : Tendsto (fun i => C * (u i).mean (A.indicator fun _ => (1:ℝ))) F (𝓝 0) := by
    unfold Rare at h
    simpa only [mul_zero] using h.const_mul C
  refine squeeze_zero_norm (fun i => ?_) he
  rw [Real.norm_eq_abs, ← Weights.mean_mul]
  exact ((u i).abs_mean f).trans ((u i).mean_mono hf)

theorem Rare.vanishes (h : Rare u F A) {f : Param → ℝ} {C : ℝ}
    (hf : ∀ p, |f p| ≤ C) (hz : ∀ p ∉ A, f p = 0) :
    Tendsto (fun i => (u i).mean f) F (𝓝 0) := by
  refine h.dominates (C := C) fun p => ?_
  by_cases hp : p ∈ A
  · simpa only [indicator_of_mem hp,mul_one] using hf p
  · simp [hp,hz p hp]

theorem Rare.mono (h : Rare u F A) (hs : B ⊆ A) : Rare u F B := by
  refine h.vanishes (C := 1) ?_ ?_
  · intro p
    by_cases hp : p ∈ B <;> simp [hp]
  · intro p hp
    exact indicator_of_notMem (fun h => hp (hs h)) _

theorem Rare.union (ha : Rare u F A) (hb : Rare u F B) : Rare u F (A ∪ B) := by
  unfold Rare at *
  have hh := ha.add hb
  rw [zero_add] at hh
  refine squeeze_zero_norm (fun i => ?_) hh
  rw [Real.norm_eq_abs,← Weights.mean_add]
  refine ((u i).abs_mean _).trans ((u i).mean_mono ?_)
  intro p
  by_cases h₁ : p ∈ A <;> by_cases h₂ : p ∈ B <;> simp [h₁,h₂]

theorem Rare.empty (u : ι → Weights) (F : Filter ι) : Rare u F ∅ := by
  unfold Rare
  simp only [indicator_empty,Pi.zero_def,Weights.mean_const]
  exact tendsto_const_nhds

theorem Rare.finiteUnion {s : Finset α} {E : α → Set Param} (h : ∀ i ∈ s, Rare u F (E i)) :
    Rare u F (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rare.empty u F
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Pythagorean
