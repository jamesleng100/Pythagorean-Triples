import Pythagorean.CodeCanonical

/-!
# Counting the distinct entries of a measurable enumeration
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

structure Enumeration (X I : Type) [MeasurableSpace X] [MeasurableSpace I] where
  read : ℕ → X → I
  keep : X → I → Prop
  meas : ∀ n, Measurable (read n)
  check : ∀ n, MeasurableSet {x | keep x (read n x)}

namespace Enumeration

variable (b : Enumeration X I)

def fresh (x : X) : Set ℕ := {n | b.keep x (b.read n x) ∧ ∀ m, m < n → b.read m x ≠ b.read n x}

def Full (x : X) := ∀ i, b.keep x i → ∃ n, b.read n x = i

def domain (n : ℕ) : Set X := {x | n ∈ b.fresh x}

theorem domain_meas (n : ℕ) : MeasurableSet (b.domain n) :=
  (b.check n).inter <| Codes.all_meas (p := fun x m => m < n → b.read m x ≠ b.read n x) fun m =>
    Codes.imp_meas (MeasurableSet.const (m < n)) (measurableSet_eq_fun (b.meas m) (b.meas n)).compl

theorem unique {x : X} {n m : ℕ} (hn : n ∈ b.fresh x) (hm : m ∈ b.fresh x)
    (he : b.read n x = b.read m x) : n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (hm.2 n h he).elim
  · exact h
  exact (hn.2 m h he.symm).elim

theorem fresh_cover {x : X} (hx : b.Full x) {i : I} (hi : b.keep x i) :
    ∃ n ∈ b.fresh x, b.read n x = i := by
  classical
  let n := Nat.find (hx i hi)
  have hn : b.read n x = i := Nat.find_spec (hx i hi)
  exact ⟨n,⟨hn.symm ▸ hi,fun m h he => (Nat.find_min (hx i hi) h) (he.trans hn)⟩,hn⟩

def graph (n : ℕ) (x : X) : X × I := (x,b.read n x)

theorem graph_meas (n : ℕ) : Measurable (b.graph n) := measurable_id.prodMk (b.meas n)

def lift (μ : Measure X) : Measure (X × I) :=
  Measure.sum fun n => (μ.restrict (b.domain n)).map (b.graph n)

def fibreSum (f : X × I → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' n, (b.domain n).indicator (fun y => f (b.graph n y)) x

theorem over_meas {f : X × I → ℝ≥0∞} (hf : Measurable f) : Measurable (b.fibreSum f) :=
  Measurable.ennreal_tsum fun n => (hf.comp (b.graph_meas n)).indicator (b.domain_meas n)

variable {μ : Measure X}

theorem lintegral_lift {f : X × I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂b.lift μ) = ∫⁻ x, b.fibreSum f x ∂μ := by
  unfold fibreSum
  rw [lift,lintegral_sum_measure,lintegral_tsum (fun n =>
    show AEMeasurable ((b.domain n).indicator (fun y => f (b.graph n y))) μ from
    ((hf.comp (b.graph_meas n)).indicator (b.domain_meas n)).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hf (b.graph_meas n),lintegral_indicator (b.domain_meas n)]

theorem ae_lift {p : X × I → Prop} (hm : MeasurableSet {w | p w}) (h : ∀ᵐ x ∂μ, ∀ i, b.keep x i → p (x,i)) :
    ∀ᵐ w ∂b.lift μ, p w := by
  rw [lift,Measure.ae_sum_iff]
  intro n
  refine (ae_map_iff (b.graph_meas n).aemeasurable hm).mpr ?_
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (b.domain_meas n)] with x hx hn
  exact hx _ hn.1

end Enumeration
end Pythagorean

