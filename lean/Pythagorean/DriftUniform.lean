import Pythagorean.DriftCombine
import Pythagorean.DriftAvoid

/-!
# The single-scale additive estimate under cyclic structure
-/

noncomputable section

namespace Pythagorean

open Gaussian Principal Bands Deviations Infinitesimal Filter
open scoped Topology Classical

namespace Drift

variable {ι : Type} {p q k : ℕ} {B τ K δ : ℝ} {P : Ultrafilter ι} {N : ι → ℕ}
    {U : ι → D → ℝ}

theorem along (hs : Cube.Structure) (t : Turn p) (u : Turn q) (hne : p ≠ q)
    (hb : 0 ≤ B) (hτ : 0 < τ) (hk : 0 ≤ K) (hδ : 0 < δ)
    (hn : ∀ i, 0 < N i) (ht : Tendsto N P atTop)
    (s : ∀ i, Split (U i) k B) (C : ι → Four → ℝ) :
    Below P N (fun i => hits (sample (forms t u) (N i)) (Event t u (U i) (C i) τ K (N i)))
      (fun i => δ * scale (N i)) := by
  obtain ⟨γ,hr⟩ := table_tests hs (independent t u hne) (Cube.oblique_forms t u) hn ht s C
  let f := fun i => (s i).coef
  have hc : IsCompact (Set.Icc (0 : Coefs k) 1) := isCompact_Icc
  obtain ⟨b,_,hl⟩ := hc.ultrafilter_le_nhds (P.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in (P : Filter ι), f i ∈ Set.Icc 0 1 from
      Eventually.of_forall fun i =>
        ⟨fun j => ((s i).coef_mem j).1,fun j => ((s i).coef_mem j).2⟩))
  have hlim : Tendsto f P (𝓝 b) := hl
  have hzero : Tendsto (fun i => 2*tolerance (N i)*K) P (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul,tolerance] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat.comp ht).const_mul 2).mul_const K)
  refine local_to_global hδ ht hr ?_
  intro x
  obtain ⟨O,ε,ho,he,h⟩ := trap t u hne hτ hδ γ b x hb hk
  refine ⟨O,ε,ho,he,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hlim ε he,hzero.eventually (Iio_mem_nhds he)]
    with i hi hi'
  intro z hz ha hd
  exact ⟨axis_pos hz,h (N i) (U i) (s i) (C i) hi hi' z hz ha hd⟩

end Drift

theorem Cube.Structure.one_scale (hs : Cube.Structure) : OneScale := by
  intro p q t u hne l τ K ζ hτ hk hz
  obtain ⟨k,B,hb,hd⟩ := decomposition l
  by_contra hf
  have hh (i : ℕ) : ∃ N ≥ i+1, ∃ U C, bounded U l ∧
      ζ * scale N ≤ hits (sample (forms t u) N) (Event t u U C τ K N) := by
    by_contra! hn
    exact hf (eventually_atTop.mpr ⟨i+1,fun n hN U C hu => hn n hN U C hu⟩)
  choose N hN U C hu hbad using hh
  let P := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (P : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn (i) : 0 < N i := (Nat.succ_pos i).trans_le (hN i)
  have hl : Tendsto N P atTop :=
    (tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hN i)) tendsto_id).mono_left hp
  let s := fun i => Classical.choice (hd (U i) (hu i))
  have h := Drift.along hs t u hne hb hτ (zero_le_one.trans hk) (half_pos hz) hn hl s C
  obtain ⟨i,hi⟩ := (h _ (half_pos (half_pos hz))).exists
  linarith only [hi,hbad i,mul_pos hz (scale_pos (N i))]

end Pythagorean

