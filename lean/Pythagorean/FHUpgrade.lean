import Pythagorean.FHNull

/-!
# A U² remainder estimate suffices for every fixed higher Gowers order
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Scale

theorem lift_uniform {S : Scale} {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {K : S.Arr}
    (hi : Inverse) (hk : Probability K) (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i))
    (hu : Tendsto (fun i => moment 1 (cut (N i) (S.M i) (f i) -
      smooth (N i) (K i) (f i))) S.U (𝓝 0)) (d : ℕ) :
    Tendsto (fun i => moment d (cut (N i) (S.M i) (f i) -
      smooth (N i) (K i) (f i))) S.U (𝓝 0) := by
  let v := segment S N f - filtered K (segment S N f)
  have h : Null 1 v := by
    simpa only [Null,v,segment,filtered,Pi.sub_apply,conv_cut (hN _)] using hu
  have h₂ : Null 1 (half v) := by
    unfold Null at h
    change Tendsto (fun i => moment 1 (fun x => (2:ℂ)⁻¹ * v i x)) S.U (𝓝 0)
    simpa only [moment_mul,mul_zero] using h.const_mul (‖(2:ℂ)⁻¹‖^(2^(1+1:ℕ)))
  have hn := (remove_half _ _ (lift_half hi hk hN hf h₂ d)).prev
  simpa only [Null,segment,filtered,Pi.sub_apply,conv_cut (hN _)] using hn

/-- No period, spectrum, growth assumption on the prefix, or positivity
assumption on K is needed for the upgrade. All norms are normalized by M. -/
theorem upgrade (hi : Inverse) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∀ [Fact M.Prime], L ≤ M →
      ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f → ∀ K : ZMod M → ℂ,
        avg (fun x => ‖K x‖) = 1 →
        moment 1 (cut N M f - smooth N K f) ≤ δ^4 →
        moment d (cut N M f - smooth N K f) ≤ ε^(2^(d+1)) := by
  classical
  by_contra hh
  have bad (i : ℕ) : ∃ M : ℕ, ∃ hM : Fact M.Prime, i ≤ M ∧
      ∃ N : ℕ, N ≤ M ∧ ∃ f : ℕ → ℂ, Multiplicative f ∧ ∃ K : ZMod M → ℂ,
        avg (fun x => ‖K x‖) = 1 ∧
        moment 1 (cut N M f - smooth N K f) ≤ (1/((i:ℝ)+1))^4 ∧
        ε^(2^(d+1)) < moment d (cut N M f - smooth N K f) := by
    by_contra h
    apply hh
    refine ⟨i,1/((i:ℝ)+1),by positivity,?_⟩
    intro M hM hm N hn f hf K hk h₂
    exact le_of_not_gt fun ht => h ⟨M,hM,hm,N,hn,f,hf,K,hk,h₂,ht⟩
  choose M hM hm N hn f hf K hk h₂ hd using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let S : Scale := ⟨U,hu,M,fun i => (hM i).out,
    (tendsto_atTop_mono (f := id) hm tendsto_id).mono_left hu⟩
  have hseq : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
  have ht := hseq.pow 4
  rw [zero_pow (by decide : 4 ≠ 0)] at ht
  have hs := lift_uniform (S := S) (N := N) (f := f) (K := K) hi hk hn hf
    (squeeze_zero (fun i => moment_nn _ _) h₂ ht) d
  obtain ⟨i,h⟩ := (hs.eventually (gt_mem_nhds (pow_pos he (2^(d+1))))).exists
  exact h.not_ge (hd i).le

end Pythagorean.Cube.FH
