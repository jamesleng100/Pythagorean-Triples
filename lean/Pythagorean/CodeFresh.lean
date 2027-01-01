import Pythagorean.CodePartner

/-!
# Removing repetitions in a fibre without reordering the list
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}
open Components

variable {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
    {a : Components.Order} {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]
    {t s : Tuple}
variable {F : ℕ → Tuple}

def fresh (π₀ : Measure (Three X)) (b : Position → Measure X) (a : Components.Order)
    (F : ℕ → Tuple) : Set ℕ :=
  {n | Legal π₀ b a (F n) ∧ ∀ m, m < n → F m ≠ F n}

theorem fresh_cover (hF : ∀ d, Legal π₀ b a d → ∃ n, F n = d) (ht : Legal π₀ b a t) :
    ∃ n ∈ fresh π₀ b a F, F n = t := by
  classical
  let n := Nat.find (hF t ht)
  have hn : F n = t := Nat.find_spec (hF t ht)
  exact ⟨n,⟨hn.symm ▸ ht,fun m h he => (Nat.find_min (hF t ht) h) (he.trans hn)⟩,hn⟩

theorem fresh_inj {n m : ℕ} (hn : n ∈ fresh π₀ b a F) (hm : m ∈ fresh π₀ b a F)
    (he : F n = F m) : n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (hm.2 n h he).elim
  · exact h
  exact (hn.2 m h he.symm).elim

theorem fresh_orthonormal (p : Pairs π₀ b) (a : Components.Order) (F : ℕ → Tuple) :
    Orthonormal ℂ (fun n : fresh π₀ b a F => vector (b a.i) (F n).1) := by
  constructor
  · intro i
    have h := circ_unit (b a.i) (decode_single (F i).1)
    unfold vector
    nlinarith [norm_nonneg (circ (b a.i) (decode_single (F i).1))]
  intro n m hne
  have hn := n.property.1
  have hm := m.property.1
  rcases exact_dichotomy p hn.matched.exact_first hm.matched.exact_first with h|h
  · exact (hne (Subtype.ext (fresh_inj n.property m.property (Legal.unique p hn hm h)))).elim
  exact h

theorem fresh_active (p : Pairs π₀ b) (a : Components.Order) {n : ℕ}
    (hn : n ∈ fresh π₀ b a F) :
    vector (b a.i) (F n).1 ∈ tested π₀ b a :=
  Exact.in_active p hn.1.matched.exact_first

theorem fresh_orthogonal (p : Pairs π₀ b) (hF : ∀ d, Legal π₀ b a d → ∃ n, F n = d)
    {w : Space (b a.i)} (hw : ∀ n ∈ fresh π₀ b a F, ⟪vector (b a.i) (F n).1,w⟫_ℂ = 0)
    (e : Exact π₀ a h) : ⟪circ (b a.i) e.meas,w⟫_ℂ = 0 := by
  obtain ⟨d,hd,he⟩ := legal_of_exact p e
  obtain ⟨n,hn,rfl⟩ := fresh_cover hF hd
  obtain ⟨z,hz⟩ := he.symm
  rw [hz,inner_smul_left,hw n hn,mul_zero]

theorem fresh_meas {Y : Type} [MeasurableSpace Y]
    {ν : Y → Measure (Three X)} [∀ y, IsProbabilityMeasure (ν y)] (hν : Measurable ν)
    {d : Y → Position → Measure X} [∀ y i, IsProbabilityMeasure (d y i)]
    (hd : ∀ i, Measurable (fun y => d y i)) (a : Components.Order) {G : ℕ → Y → Tuple}
    (hG : ∀ n, Measurable (G n)) (n : ℕ) :
    MeasurableSet {y | n ∈ fresh (ν y) (d y) a (fun j => G j y)} := by
  refine (match_meas hν hd a (hG n)).inter ?_
  exact all_meas fun m => imp_meas (MeasurableSet.const (m < n))
    (measurableSet_eq_fun (hG m) (hG n)).compl

end Pythagorean.Codes

