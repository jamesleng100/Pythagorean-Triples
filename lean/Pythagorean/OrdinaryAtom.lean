import Pythagorean.MassThreshold
import Pythagorean.FinitePrimeValues

/-!
# An ordinary interval atom forces the finite-value property at primes
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Filter Set Sieve Concentration

variable {ι G : Type} [CommGroup G] {η : D →* G}

theorem Data.fixed_atom (d : Data ι G) (he : ∀ i, d.η i = η)
    {v : ι → G} (hv : 0 < d.atom 0 v) : FinitePrimeValues η := by
  classical
  obtain ⟨c,hc,hu,δ,hδ,hs⟩ := d.threshold hv
  let j : G →* (ι → G) := MonoidHom.pi fun _ => MonoidHom.id G
  let H := (d.shifts c).comap j
  obtain ⟨s,hh⟩ := d.shift_cover hc hu.le
  have hw (x : H) : ∃ w : s, j x.val =ᶠ[(d.P : Filter ι)] w.val := by
    obtain ⟨w,hw,ht⟩ := hh _ x.property
    exact ⟨⟨w,hw⟩,ht⟩
  choose r hr using hw
  have hi : Function.Injective r := by
    intro x y h
    have hx := hr x
    rw [h] at hx
    obtain ⟨i,hi⟩ := (hx.trans (hr y).symm).exists
    exact Subtype.ext hi
  refine ⟨H,Finite.of_injective r hi,(d.sparse_shifts hδ hs).mono ?_⟩
  intro p hp
  have h : d.value p = j (η (posNat p)) := by
    funext i
    change d.η i (posNat p) = η (posNat p)
    rw [he]
  rw [mem_ofPred_eq,h]
  exact hp

def Diffuse (η : D →* G) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ v : G,
    mean N (fun n => flag (η (posNat n) = v)) < ε

theorem diffuse_of_not_finite (h : ¬ FinitePrimeValues η) : Diffuse η := by
  intro ε he
  rw [eventually_atTop]
  by_contra! hn
  choose N hN v hv using fun n => hn (n+1)
  let P := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto (fun i => (N i:ℝ)) (P : Filter ℕ) atTop := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    exact tendsto_atTop_mono (fun i => Nat.cast_le.mpr ((Nat.le_succ i).trans (hN i)))
      tendsto_natCast_atTop_atTop
  let d : Data ℕ G := ⟨P,fun i => N i,fun i => by
    exact_mod_cast (Nat.succ_pos i).trans_le (hN i),ht,fun _ => η⟩
  apply h
  refine d.fixed_atom (fun _ => rfl) (v := v) (he.trans_le ?_)
  apply ge_of_tendsto (d.converges 0 v)
  filter_upwards with i
  simpa only [Data.mass,mean,Data.length,Real.exp_zero,one_mul,Data.indicator,Data.label,d] using hv i

end Pythagorean.PrimeScale

