import Pythagorean.HKStable

/-!
# A derivative criterion for descending one factor
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {p : S.Ph}

theorem Lower.nonnul (h : Lower d p) : ¬ Null d (val p) := by
  intro hn
  have hh := h.inv _ (disk_val p) hn
  rw [← val_mul,mul_inv_cancel] at hh
  have h1 : val (1 : S.Ph) = 1 := by funext i x; exact Circle.coe_one
  exact Silent.one_false (h1 ▸ hh : Silent (1 : S.Arr))

theorem Character.nonnul (h : Character d p) : ¬ Null (d+1) (val p) := by
  intro hn
  have hg (i : ℕ) : ∃ t : S.G i, moment d (diff t (val p i)) ≤ moment (d+1) (val p i) := by
    obtain ⟨t,_,ht⟩ := exists_min_image univ (fun t => moment d (diff t (val p i))) univ_nonempty
    refine ⟨t,?_⟩
    change moment d (diff t (val p i)) ≤ avg fun x => moment d (diff x (val p i))
    rw [← avg_const (I := S.G i) (moment d (diff t (val p i)))]
    exact avg_mono fun x => ht x (mem_univ x)
  choose t ht using hg
  apply (h t).nonnul
  rw [val_delta]
  exact squeeze_zero (fun _ => moment_nn _ _) ht hn

def translatePh (a : S.Vec) (p : S.Ph) : S.Ph := fun i x => p i (x+a i)

theorem Character.shift (h : Character d p) (a : S.Vec) (ha : Algebra S d) :
    Character d (translatePh a p) := by
  intro t
  have he : delta t (translatePh a p) = delta (t+a) p * (delta a p)⁻¹ := by
    funext i x
    simp only [translatePh,delta,Pi.mul_apply,Pi.inv_apply,Pi.add_apply,add_assoc,
      ← div_eq_mul_inv,div_div_div_cancel_right]
  rw [he]
  exact ((ha _ (h _)).mul (ha _ (h a).inv)).lower

theorem silent_of_all {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {U : Ultrafilter ℕ} (f : (i : ℕ) → I i → ℂ)
    (h : ∀ x : (i : ℕ) → I i, Tendsto (fun i => f i (x i)) U (𝓝 0)) :
    Tendsto (fun i => cmean (f i)) U (𝓝 0) := by
  have he (i : ℕ) : ∃ x, ∀ t, ‖f i t‖ ≤ ‖f i x‖ := by
    obtain ⟨x,_,hx⟩ := exists_max_image univ (fun t => ‖f i t‖) univ_nonempty
    exact ⟨x,fun t => hx t (mem_univ _)⟩
  choose x hx using he
  exact squeeze_zero_norm (fun i => Sieve.mean_bound (hx i))
    (tendsto_zero_iff_norm_tendsto_zero.mp (h x))

theorem Character.of_signal (h : Character d p) (hp : ¬ Silent (val p)) : Lower d p := by
  intro f hf hn
  let u (i : ℕ) (t : S.G i) := cmean fun x =>
    f i x * val p i x * conj (val p i (x+t))
  have hz : Tendsto (fun i => cmean (u i)) S.U (𝓝 0) := by
    apply silent_of_all
    intro t
    have he : (fun i => u i (t i)) = fun i => cmean ((f * val ((delta t p)⁻¹)) i) := by
      funext i
      apply congrArg cmean
      funext x
      simp only [u,Pi.mul_apply,val,Pi.inv_apply,delta,inv_div,div_eq_mul_inv,Circle.coe_mul,
        Circle.coe_inv_eq_conj,mul_assoc,map_mul,starRingEnd_self_apply]
      ring
    rw [he]
    exact (h t).inv f hf hn
  have hg (i : ℕ) : cmean (u i) = cmean ((f * val p) i) * conj (cmean (val p i)) := by
    unfold u
    rw [exchange]
    have he (x : S.G i) : cmean (fun t => val p i (x+t)) = cmean (val p i) := by
      simpa only [add_comm _ x] using translate (val p i) x
    simp only [Sieve.mean_mul,mean_conj,he,mean_mul_right]
    rfl
  simp_rw [hg] at hz
  obtain ⟨ε,he,he'⟩ := persistent (fun i => norm_nonneg (cmean (val p i)))
    (fun hn' => hp (tendsto_zero_iff_norm_tendsto_zero.mpr hn'))
  rw [tendsto_zero_iff_norm_tendsto_zero] at hz
  have ht := hz.div_const ε
  rw [zero_div] at ht
  rw [Silent,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ ht
  filter_upwards [he'] with i hi
  rw [norm_mul,RCLike.norm_conj,le_div_iff₀ he]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

end Pythagorean.Cube.Scale

