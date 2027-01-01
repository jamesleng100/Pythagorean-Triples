import Pythagorean.LineFibres

/-!
# Extraction of a fixed third label by weak testing

Only the first two tests are required to lie on prescribed lines.
The last test can be an arbitrary L² function.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set Labels
open scoped InnerProductSpace ComplexConjugate Topology

variable {Y A H Λ ι : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup Λ] {σ : H →* Λ} {γ : D → Λ}
  {L : Finset H} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ}
  {R : H →* AddAut A} {h : D → Y → H} {F : A → Y → Circle}
  {u : ι → Weights} {P : Filter ι}

def PairSignal (T : Action μ) (u : ι → Weights) (P : Filter ι)
    (φ ψ : Y → Circle) (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace Y := m
  ∃ (w : Param → Y → ℂ) (v : Lp ℂ 2 μ), (∀ p, Disk U (w p)) ∧
    ¬ Tendsto (fun i => (u i).mean fun p =>
      ∫ y, (w p y * ((φ (T.T (legOne p) y):ℂ) * (ψ (T.T (legTwo p) y):ℂ)) *
        conj (v y)).re ∂μ) P (𝓝 0)

theorem PairSignal.relation_exists {x z : A} (hs : PairSignal T u P (F x) (F z) U)
    (l : LineLaw T R h F U) (hu : U ≤ m) (hz : ∀ t, t ≠ 0 → ZeroLine μ U (F t))
    (hn : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y)) :
    ∃ t, ¬ Rare u P (relation σ γ R L x z t) := by
  obtain ⟨w,v,hw,hs⟩ := hs
  by_contra! hr
  have hd (p : Param) : Disk m (fun y => w p y * product T F x z p y) :=
    ((hw p).mono hu).mul ((disk_circle ((l.entry x).comp (T.preserves (legOne p)).measurable)).mul
      (disk_circle ((l.entry z).comp (T.preserves (legTwo p)).measurable)))
  choose b hb hb' using fun p => (hd p).rep (μ := μ)
  have ht := weak_testing b u P hb' (tests μ U F)
    (pair_null_on_tests l hu hz hn hr hw hb hb')
    (fun r hr' p => perpendicular l hu (hw p) (hb p) r hr') v
  apply hs
  refine ht.congr' (Eventually.of_forall fun k => (u k).mean_congr fun p _ => ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb p] with y hy
  rw [hy]
  rfl

end Pythagorean.Lines

