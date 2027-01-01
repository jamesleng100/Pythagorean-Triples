import Pythagorean.LabelDiscrete

/-!
# A standard Borel record of the base data

The record contains the conditional state on countably many test
events, the list of names with membership flags, and each vector
tested against countably many vectors. One may disintegrate over this
record even though the base sigma algebra need not be standard Borel.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open scoped InnerProductSpace InnerProduct

variable (ψ : Space A → k.V)

structure Aligned (x y : A.X) : Prop where
  same : state A x = state A y
  labels : ∀ c, k.present x c ↔ k.present y c
  vectors : ∀ c, k.present x c → ψ (⟨x⟩,c) = ψ (⟨y⟩,c)

theorem Aligned.symm {k : Kind A P} {ψ : Space A → k.V} {x y : A.X} (h : k.Aligned ψ x y) :
    k.Aligned ψ y x :=
  ⟨h.same.symm,fun c => (h.labels c).symm,fun c hc => (h.vectors c ((h.labels c).mpr hc)).symm⟩

theorem record_exists (hm : StronglyMeasurable ψ) :
    ∃ (Y : Type) (m : MeasurableSpace Y) (_ : @StandardBorelSpace Y m) (π : A.X → Y),
      Measurable[A.U,m] π ∧
      ∀ x y, k.lines.Full x → k.lines.Full y → π x = π y → k.Aligned ψ x y := by
  letI := k.separable
  letI : Countable (samples A.X) := (samples_countable A.X).to_subtype
  let Z := (samples A.X → ℝ) × (ℕ → Name × ℕ × (ℕ → ℂ))
  let S (n : ℕ) := {x | k.present x (k.L n x)}
  let w (x : A.X) (n : ℕ) := ψ (⟨x⟩,k.L n x)
  let π (x : A.X) : Z :=
    (fun E => (state A x).real E.val,
     fun n => (k.L n x,(S n).indicator 1 x,fun m => ⟪w x n,denseSeq k.V m⟫_ℂ))
  have hv (n : ℕ) : MeasurableSet[A.U] (S n) :=
    k.F.layer_base k.τ (show Measurable[A.U,A.U] (id : A.X → A.X) from fun _ hs => hs) (k.lists.1 n)
  have hπ : Measurable[A.U,inferInstance] π := by
    have ha : Measurable[A.U,inferInstance]
        (fun x => fun E : samples A.X => (state A x).real E.val) :=
      measurable_pi_lambda _ (fun E : samples A.X =>
        mass_meas (μ := A.μ) A.closed.1 (sample_meas E.property))
    letI : MeasurableSpace A.X := A.U
    refine ha.prodMk ?_
    refine measurable_pi_lambda _ fun n => (k.lists.1 n).prodMk
      ((measurable_one.indicator (hv n)).prodMk ?_)
    have ht : StronglyMeasurable (fun x => w x n) :=
      hm.comp_measurable (Ground.wrap_base.prodMk (k.lists.1 n))
    exact measurable_pi_lambda _ fun m => (ht.inner stronglyMeasurable_const).measurable
  refine ⟨Z,inferInstance,inferInstance,π,hπ,?_⟩
  intro x y hx hy he
  have h₁ (n) := congrFun (congrArg Prod.snd he) n
  have hl (n) : k.L n x = k.L n y := congrArg Prod.fst (h₁ n)
  have hs (n) : x ∈ S n ↔ y ∈ S n := by
    have ht : (S n).indicator (1 : A.X → ℕ) x = (S n).indicator 1 y :=
      congrArg (fun z => z.2.1) (h₁ n)
    by_cases h : x ∈ S n <;> by_cases h' : y ∈ S n <;> simp [h,h'] at ht ⊢
  refine ⟨?_,?_,?_⟩
  · apply Components.ext
    intro E hE
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (congrFun (congrArg Prod.fst he) ⟨E,hE⟩)
  · intro c
    constructor
    · intro hc
      obtain ⟨n,rfl⟩ := hx c hc
      rw [hl]
      exact (hs n).mp hc
    intro hc
    obtain ⟨n,rfl⟩ := hy c hc
    rw [← hl]
    exact (hs n).mpr hc
  intro c hc
  obtain ⟨n,rfl⟩ := hx c hc
  have ht : w x n = w y n :=
    eq_of_dense_inner (congrFun (congrArg (fun z => z.2.2) (h₁ n)))
  exact ht.trans (congrArg (fun c => ψ (⟨y⟩,c)) (hl n).symm)

end Kind
end Pythagorean.Codes

