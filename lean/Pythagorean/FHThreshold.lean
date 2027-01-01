import Pythagorean.FHNull

/-!
# A single threshold for all sufficiently divisible periods and sufficiently wide kernels
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Scale Fejer

def Small (d : ℕ) (ε : ℝ) (Q W M N : ℕ) [Fact M.Prime] (f : ℕ → ℂ) : Prop :=
  moment d (cut N M f - smooth N (weight Q W : ZMod M → ℂ) f) ≤ ε^(2^(d+1))

/-- A choice in a cofinal family of Fejér kernels works simultaneously for
all functions, all prefix lengths and all primes of sufficient size. -/
def Available (d : ℕ) (ε : ℝ) : Prop :=
    ∃ r : ℕ, 0 < r ∧ ∀ Q W M : ℕ, ∀ [Fact M.Prime], r.factorial ∣ Q → 0 < Q →
      r*Q ≤ W → 2*W ≤ M → ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
        Small d ε Q W M N f

theorem available_of_limit (d : ℕ) {ε : ℝ} (he : 0 < ε)
    (hseq : ∀ (S : Scale) (A : Window S) (N : ℕ → ℕ) (f : ℕ → ℕ → ℂ),
      (∀ i, N i ≤ S.M i) → (∀ i, Multiplicative (f i)) →
      Tendsto (fun i => moment d (cut (N i) (S.M i) (f i) -
        smooth (N i) (A.K i) (f i))) S.U (𝓝 0)) :
    Available d ε := by
  classical
  unfold Available
  by_contra h
  have bad (i : ℕ) : ∃ Q W M : ℕ, ∃ hM : Fact M.Prime, (i+1).factorial ∣ Q ∧ 0 < Q ∧
      (i+1)*Q ≤ W ∧ 2*W ≤ M ∧ ∃ N : ℕ, N ≤ M ∧ ∃ f : ℕ → ℂ, Multiplicative f ∧
        ¬ @Small d ε Q W M N hM f := by
    by_contra hn
    exact h ⟨i+1,Nat.succ_pos _,fun Q W M hM hr hQ hw hm N hN f hf =>
      Classical.byContradiction fun hh => hn ⟨Q,W,M,hM,hr,hQ,hw,hm,N,hN,f,hf,hh⟩⟩
  choose Q W M hM hr hQ hw hm N hN f hf hb using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hg : Tendsto M U atTop := by
    refine (tendsto_atTop_mono (f := id) (g := M) (fun i => ?_) tendsto_id).mono_left hu
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (hQ i)).trans
      ((hw i).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (hm i))))
  let S : Scale := ⟨U,hu,M,fun i => (hM i).out,hg⟩
  have hp (i : ℕ) : 0 < W i := (Nat.mul_pos (Nat.succ_pos _) (hQ i)).trans_le (hw i)
  have hnz (i : ℕ) : (Q i:S.G i) ≠ 0 := by
    have hl := (Nat.le_mul_of_pos_left (Q i) (Nat.succ_pos i)).trans (hw i)
    have hl' : Q i < S.M i := by change Q i < M i; have := hm i; have := hp i; omega
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => hl'.not_ge (Nat.le_of_dvd (hQ i) hd)
  have hd (k : ℕ) (hk : 0 < k) : ∀ᶠ i in S.U, k ∣ Q i :=
    (S.large k).mono fun i hi' => (Nat.dvd_factorial hk (hi'.trans (Nat.le_succ i))).trans (hr i)
  have ht : Tendsto (fun i => (Q i:ℝ)/W i) S.U (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left S.free)
    have hw' := hp i
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hw i
  let A : Window S := ⟨Q,W,hnz,hm,hp,hd,ht⟩
  have hlim := hseq S A N f hN hf
  obtain ⟨i,hi'⟩ := (hlim.eventually (gt_mem_nhds (pow_pos he (2^(d+1))))).exists
  exact hb i hi'.le

theorem threshold (hi : Inverse) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    Available d ε :=
  available_of_limit d he fun _ A _ _ hn hf => A.uniform hi hn hf d

/-- The U² threshold does not require an inverse assumption. -/
theorem threshold_two {ε : ℝ} (he : 0 < ε) : Available 1 ε :=
  available_of_limit 1 he fun _ A _ _ hn hf => A.uniform_two hn hf

end Pythagorean.Cube.FH
