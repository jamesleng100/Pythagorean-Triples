import Pythagorean.HKControl

/-!
# Extracting a finite family of acceptable phase tests
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ}

theorem eventual_test {B : Set TestList} (hB : Bar B)
    {f : S.Arr} {p : S.Ph} (hp : Character d p) (hs : ¬ Silent (f * val p)) :
    ∃ t ∈ B, ∀ᶠ i in S.U, Meets d (f i) t := by
  unfold Silent at hs
  rw [tendsto_zero_iff_norm_tendsto_zero] at hs
  obtain ⟨η,he,ht⟩ := persistent (fun _ => norm_nonneg _) hs
  obtain ⟨r,hr⟩ := testLevel_small he
  choose a ha using hp.control
  obtain ⟨m,hm⟩ := hB r a
  refine ⟨_,hm,?_⟩
  filter_upwards [ht,eventually_all.mpr (fun k : Fin m => ha k.val)] with i hi hu
  rw [meets_path]
  exact ⟨p i,hr.le.trans hi,fun k hk => hu ⟨k,hk⟩⟩

theorem Inverse.finite (hi : Inverse) : FiniteInverse := by
  classical
  intro d hd ε he B hB
  obtain ⟨e,he'⟩ := exists_surjective_nat TestList
  by_contra hh
  have bad (n : ℕ) : ∃ M : ℕ, ∃ hM : Fact M.Prime, n ≤ M ∧
      ∃ f : ZMod M → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧ ε ≤ moment (d+1) f ∧
        ∀ t ∈ (range n).image e, t ∈ B → ¬Meets d f t := by
    by_contra hn
    apply hh
    refine ⟨n,(range n).image e,?_⟩
    intro M hM hm f hf h
    by_contra hb
    exact hn ⟨M,hM,hm,f,hf,h,fun t ht hB' ha => hb ⟨t,ht,hB',ha⟩⟩
  choose M hM hm f hf hε hbad using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let S : Scale := ⟨U,hu,M,fun i => (hM i).out,
    (tendsto_atTop_mono (f := id) hm tendsto_id).mono_left hu⟩
  have h : ¬ Null (S := S) (d+1) f := by
    intro hz
    obtain ⟨i,hi'⟩ := (Tendsto.eventually hz (gt_mem_nhds he)).exists
    exact hi'.not_ge (hε i)
  obtain ⟨p,hp,hs⟩ := (hi.factors S d).2 f hf h
  obtain ⟨t,ht,ht'⟩ := eventual_test hB hp hs
  obtain ⟨n,hn⟩ := he' t
  obtain ⟨i,hi',hi''⟩ := (ht'.and (S.large (n+1))).exists
  exact hbad i t (mem_image.mpr ⟨n,mem_range.mpr hi'',hn⟩) ht hi'

end Pythagorean.Cube.Scale
