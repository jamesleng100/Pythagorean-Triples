import Pythagorean.Mean

/-!
# Comparison with ordinary parameter triangles

For a fixed outer grid the weights have a bound by a constant times the
uniform area density of the enclosing triangle. The constant can depend on
the outer grid. The filter order keeps this dependence harmless.
-/

noncomputable section

namespace Pythagorean

open Set Filter
open scoped Topology

theorem param_injective : Function.Injective (fun p : Param => (p.m,p.n)) := by
  rintro ⟨m,n,h₁,h₂⟩ ⟨a,b,h₃,h₄⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

theorem finite_triangle (N : ℕ) : Set.Finite {p : Param | p.m ≤ N} := by
  have hs := ((Set.finite_Iic N).prod (Set.finite_Iic N)).preimage param_injective.injOn
  exact hs.subset fun p hp => ⟨hp, p.hnm.le.trans hp⟩

def triangle (N : ℕ) : Finset Param := (finite_triangle N).toFinset

@[simp] theorem mem_triangle (p : Param) (N : ℕ) : p ∈ triangle N ↔ p.m ≤ N :=
  Set.Finite.mem_toFinset _

/-- We divide by N². This normalization is used only for limits equal to zero. -/
def area (f : Param → ℝ) (N : ℕ) : ℝ := (∑ p ∈ triangle N, f p) / (N : ℝ)^2

theorem Weights.area_le {w : Weights} {N : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ p ∈ w.shapes, p.m ≤ N)
    (hw : ∀ p ∈ w.shapes, (w.mass p).toReal ≤ A / (N : ℝ)^2)
    {f : Param → ℝ} (hf : ∀ p, 0 ≤ f p) : w.mean f ≤ A * area f N := by
  classical
  have hsub : w.shapes ⊆ triangle N := fun p hp => (mem_triangle p N).mpr (hs p hp)
  calc
    _ ≤ ∑ p ∈ w.shapes, A / (N : ℝ)^2 * f p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hw p hp) (hf p)
    _ ≤ ∑ p ∈ triangle N, A / (N : ℝ)^2 * f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (by positivity) (hf p)
    _ = _ := by rw [← Finset.mul_sum,area]; ring

variable {ι κ : Type*} {u : ι → Weights} {l : Filter ι}

/-- Transfer of ordinary zero-density estimates to weighted limits. -/
def RespectsTriangles (u : ι → Weights) (l : Filter ι) : Prop :=
  ∀ f : Param → ℝ, (∀ p, 0 ≤ f p) → Tendsto (area f) atTop (𝓝 0) →
    Tendsto (fun i => (u i).mean f) l (𝓝 0)

def GridBound (u : ι → Weights) (l : Filter ι) : Prop :=
  ∃ (N : ι → ℕ) (A : ℝ), Tendsto N l atTop ∧ 0 ≤ A ∧
    ∀ᶠ i in l, (∀ p ∈ (u i).shapes, p.m ≤ N i) ∧
      ∀ p ∈ (u i).shapes, ((u i).mass p).toReal ≤ A / (N i : ℝ)^2

theorem GridBound.respects (h : GridBound u l) : RespectsTriangles u l := by
  obtain ⟨N,A,hN,ha,hu⟩ := h
  intro f hf ht
  have hlim : Tendsto (fun i => A * area f (N i)) l (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (ht.comp hN).const_mul A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun i => (u i).mean_nonneg hf)
    (hu.mono fun i hi => Weights.area_le ha hi.1 hi.2 hf)

theorem RespectsTriangles.curry {w : κ × ι → Weights} {k : Filter κ}
    (h : ∀ᶠ x in k, RespectsTriangles (fun i => w (x,i)) l) :
    RespectsTriangles w (k.curry l) := by
  intro f hf ht
  exact Tendsto.curry (f := fun x i => (w (x,i)).mean f) (h.mono fun x hx => hx f hf ht)

theorem RespectsTriangles.mono {k : Filter ι} (h : RespectsTriangles u l) (hk : k ≤ l) :
    RespectsTriangles u k := fun f hf ht => (h f hf ht).mono_left hk

end Pythagorean

