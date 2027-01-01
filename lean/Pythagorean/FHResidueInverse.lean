import Pythagorean.FHProgressionMeans
import Pythagorean.FHCyclic
import Pythagorean.FHGowers

/-!
# Large Gowers norm forces a large partial sum on a bounded progression
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

theorem moment_ceiling {G : Type} [AddCommGroup G] [Fintype G] (d : ℕ)
    {α : ℝ} (ha : 0 ≤ α) {f : G → ℂ} (h : ∀ x, ‖f x‖ ≤ α) :
    moment d f ≤ α^(2^(d+1)) := by
  induction d generalizing f α with
  | zero => exact pow_le_pow_left₀ (norm_nonneg _) (Sieve.mean_bound h) 2
  | succ d ih =>
    rw [moment,pow_succ' 2 (d+1),pow_mul]
    apply avg_le
    intro t
    refine ih (sq_nonneg α) (fun x => ?_)
    rw [diff,norm_mul,RCLike.norm_conj,sq]
    exact mul_le_mul (h _) (h _) (norm_nonneg _) ha

/-- A single modulus works for all functions, prefixes and ambient primes. -/
theorem small_prime_cut {d : ℕ} (ho : AtOrder d) {E : ℝ} (he : 0 < E) :
    ∃ q L : ℕ, 0 < q ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N M : ℕ, ∀ [Fact M.Prime],
      L ≤ N → N < M → ∀ f, Multiplicative f → SmallAP q N δ f →
        moment d (cut N M f) ≤ E := by
  have hc := factor_pos d
  let θ := min 1 (E/(2*factor d))
  have ht : 0 < θ := lt_min one_pos (by positivity)
  have ht' : θ^(2^(d+1)) ≤ θ := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (by positivity : (2:ℕ)^(d+1) ≠ 0)
    rw [hk,pow_succ]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le (min_le_left _ _))
  obtain ⟨q,R,hq,hr,h⟩ := structure_of_available (ho θ ht)
  obtain ⟨b,α,hb,ha,he'⟩ := kernel_choices q (Nat.cast_pos.mpr hr) ht
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(α/4))
  refine ⟨q,max L (2*R),hq,α/4,by positivity,?_⟩
  intro N M hM hl hn f hf hp
  obtain ⟨hl,hr'⟩ := max_le_iff.mp hl
  obtain ⟨K,_,_,hk,hu⟩ := h M (hr'.trans hn.le)
  have hh : 1 ≤ α/4*N := (div_le_iff₀' (by positivity : 0 < α/4)).mp
    (hL.le.trans (Nat.cast_le.mpr hl))
  have hs (x : ZMod M) : ‖smooth N K f x‖ ≤ θ := by
    have ha' := hp.smoothing hf hh (by positivity) hq (Nat.cast_nonneg R) hb hn hk x
    linarith only [ha',he',ht]
  have h₁ := (hu N hn.le f hf).2.trans ht'
  have h₂ := (moment_ceiling d ht.le hs).trans ht'
  have hw := moment_add d (cut N M f - smooth N K f) (smooth N K f)
  rw [sub_add_cancel] at hw
  refine hw.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le).trans ?_)
  have hv : θ ≤ E/(2*factor d) := min_le_right _ _
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*factor d)).mp hv]

/-- Aperiodicity at one modulus, tested on finitely many initial segments,
controls the norm of the prefix on any sufficiently long cycle. -/
theorem small_cut {s : ℕ} (ho : AtOrder (s-1)) (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∃ q L : ℕ, 0 < q ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N D : ℕ, ∀ [NeZero D],
      L ≤ N → N ≤ D → ∀ f, Multiplicative f → SmallAP q N δ f →
        gowers s (cut N D f) ≤ ε := by
  obtain ⟨d,rfl⟩ : ∃ d, s = d+2 := ⟨s-2,by omega⟩
  obtain ⟨L,η,hη,ht⟩ := disk_transfer d (by positivity : 0 < ε^(2^(d+2)))
  obtain ⟨q,L',hq,δ,hd,h⟩ := small_prime_cut ho (by positivity : 0 < η^(2^(d+2)))
  refine ⟨q,max L L',hq,δ,hd,?_⟩
  intro N D hD hl hn f hf hp
  obtain ⟨M,hM,hm,hm'⟩ := Nat.exists_prime_lt_and_le_two_mul D (NeZero.ne _)
  letI : Fact M.Prime := ⟨hM⟩
  have hh := h N M (max_le_iff.mp hl).2 (hn.trans_lt hm) f hf hp
  have hu := ht D M ((max_le_iff.mp hl).1.trans hn) hm.le hm' _ (cut_bound hf.disk) hh
  have ht' : trim D D (cut N M f) = cut N D f := by
    funext x
    obtain ⟨hx,hx'⟩ := mem_Icc.mp (place_mem x)
    have hj : place ((place x : ℕ) : ZMod M) = place x :=
      place_cast (mem_Icc.mpr ⟨hx,hx'.trans hm.le⟩)
    simp only [trim,cut,if_pos hx',hj]
  rw [ht'] at hu
  exact (gowers_le_iff _ _ he.le).mpr hu

/-- Finitary inverse form. A single positive integer q works for all
sufficiently large N. Both the offset and the endpoint may depend on f and N. -/
theorem progression_inverse (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q L : ℕ, 0 < q ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N D : ℕ, ∀ [NeZero D],
      L ≤ N → N ≤ D → ∀ f, Multiplicative f → ε ≤ gowers s (cut N D f) →
        ∃ b ∈ Icc 1 q, ∃ X : ℕ, q*X+b ≤ N ∧ δ*N < ‖∑ n ∈ Icc 1 X, f (q*n+b)‖ := by
  obtain ⟨q,L,hq,δ,hd,h⟩ := small_cut (of_inverse hi _) hs (half_pos he)
  refine ⟨q,L,hq,δ,hd,?_⟩
  intro N D hD hl hn f hf hu
  by_contra! h'
  exact (half_lt_self he).not_ge (hu.trans (h N D hl hn f hf h'))

end Pythagorean.Cube.FH
