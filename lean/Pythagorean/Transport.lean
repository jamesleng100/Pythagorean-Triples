import Pythagorean.Support

/-!
# Cancellation of the list permutations and twists

An ordered list and an independent reference list have the same permutation
and the same base multipliers. After division at each transported place,
only the square power remains. The reference list and the inverse order are
incorporated into the compact base coordinate.
-/

noncomputable section

namespace Pythagorean.Transport

open Set MeasureTheory Filter Topology

variable {V G K : Type*} {s r : ℕ}

abbrev Tuple (s : ℕ) (G : Type*) := Fin s → G
abbrev Label (s : ℕ) := Fin s → Fin s
abbrev Code (s : ℕ) (K G : Type*) := K × Label s × Tuple s G

/-- The order maps the place in the transported list to its index. -/
def ratio [CommGroup G] (φ ψ : V → Tuple s G) (order : V → Equiv.Perm (Fin s))
    (v : V) : Tuple s G := fun i => φ v (order v i) / ψ v (order v i)

def code (c : V → K) (ψ : V → Tuple s G) (order : V → Equiv.Perm (Fin s))
    (v : V) : Code s K G := (c v, (order v).symm, ψ v)

def recover [CommGroup G] (x : Code s K G × Tuple s G) : K × Tuple s G :=
  (x.1.1, fun j => x.2 (x.1.2.1 j) * x.1.2.2 j)

@[simp] theorem recover_ratio [CommGroup G] (c : V → K) (φ ψ : V → Tuple s G)
    (order : V → Equiv.Perm (Fin s)) (v : V) :
    recover (code c ψ order v, ratio φ ψ order v) = (c v, φ v) := by
  apply Prod.ext
  · rfl
  · funext j
    simp [recover, code, ratio]

theorem continuous_eval [TopologicalSpace G] {Y : Type*} [TopologicalSpace Y]
    {j : Y → Fin s} {z : Y → Tuple s G} (hj : Continuous j) (hz : Continuous z) :
    Continuous fun y => z y (j y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply ((continuous_apply (j y)).comp hz).continuousAt.congr
  have ht : ∀ᶠ x in 𝓝 y, j x ∈ ({j y} : Set (Fin s)) :=
    (hj.tendsto y).eventually ((isOpen_discrete _).mem_nhds rfl)
  filter_upwards [ht] with x hx
  exact congrArg (z x) (show j x = j y from hx).symm

theorem continuous_recover [TopologicalSpace K] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Continuous (recover (s := s) (K := K) (G := G)) := by
  apply Continuous.prodMk continuous_fst.fst
  exact continuous_pi fun j =>
    (continuous_eval ((continuous_apply j).comp continuous_fst.snd.fst)
      continuous_snd).mul ((continuous_apply j).comp continuous_fst.snd.snd)

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem ratio_measurable [MeasurableSpace V] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {φ ψ : V → Tuple s G} {order : V → Equiv.Perm (Fin s)}
    (hφ : Measurable φ) (hψ : Measurable ψ) (ho : Measurable (fun v i => order v i)) :
    Measurable (ratio φ ψ order) := by
  have he : Continuous (fun x : Fin s × Tuple s G => x.2 x.1) :=
    continuous_eval continuous_fst continuous_snd
  apply measurable_pi_lambda
  intro i
  have hi := (measurable_pi_apply i).comp ho
  exact (he.measurable.comp (hi.prodMk hφ)).div (he.measurable.comp (hi.prodMk hψ))

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem code_measurable [MeasurableSpace K] [MeasurableSpace G] [MeasurableSpace V]
    {c : V → K} {ψ : V → Tuple s G} {order : V → Equiv.Perm (Fin s)}
    (hc : Measurable c) (hψ : Measurable ψ) (ho : Measurable (fun v i => (order v).symm i)) :
    Measurable (code c ψ order) :=
  hc.prodMk (ho.prodMk hψ)

variable [MeasurableSpace V] {ν : Measure V} {S : Action ν}
  {φ ψ : V → Tuple s G} {order : V → Equiv.Perm (Fin s)}

/-- These are the synchronized transformation laws on the relative square. -/
def Linked (S : Action ν) (φ ψ : V → Tuple s G) (order : V → Equiv.Perm (Fin s)) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ᵐ v ∂ν, ∃ (τ : Equiv.Perm (Fin s)) (c : Tuple s G),
    (∀ i, order (S.T (posNat n) v) i = τ (order v i)) ∧
    (∀ j, φ (S.T (posNat n) v) (τ j) = c j * (φ v j)^(n^2)) ∧
    ∀ j, ψ (S.T (posNat n) v) (τ j) = c j * (ψ v j)^(n^2)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Linked.power (h : Linked S φ ψ order) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ v ∂ν, ratio φ ψ order (S.T (posNat n) v) = (ratio φ ψ order v)^(n^2) := by
  filter_upwards [h n hn] with v hv
  obtain ⟨τ,c,ho,hφ,hψ⟩ := hv
  funext i
  change φ _ _ / ψ _ _ = (φ _ _ / ψ _ _) ^ (n^2)
  rw [ho, hφ, hψ, Reference.twist_cancel]

end Pythagorean.Transport

