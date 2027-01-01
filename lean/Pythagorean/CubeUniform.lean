import Pythagorean.CubeMoving
import Pythagorean.SignalAvoid

/-!
# Uniformity over arbitrary varying character tests
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset Gaussian
open scoped Topology Classical

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {V : ∀ k, D →* G k}

theorem eventually_all_tests {X : ι → Type} [∀ k, Nonempty (X k)]
    (A : ∀ k, X k → Prop) (h : ∀ x : ∀ k, X k, ∀ᶠ k in (P : Filter ι), A k (x k)) :
    ∀ᶠ k in (P : Filter ι), ∀ a, A k a := by
  have hx (k : ι) : ∃ a, A k a → ∀ b, A k b := by
    by_cases ha : ∀ a, A k a
    · exact ⟨Classical.arbitrary _,fun _ => ha⟩
    obtain ⟨a,ha⟩ := not_forall.mp ha
    exact ⟨a,fun hh => (ha hh).elim⟩
  choose x hx using hx
  exact (h x).mono fun i hi => hx i hi

def Moving (P : Ultrafilter ι) (V : ∀ k, D →* G k) :=
  ∀ p : ℕ, p.Prime → ∀ᶠ k in (P : Filter ι), V k (posNat p) = 1

theorem Moving.integer (h : Moving P V) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ k in (P : Filter ι), V k (posNat n) = 1 := by
  filter_upwards [eventually_all.mpr (fun p : n.primeFactors =>
    h p.val (Nat.mem_primeFactors.mp p.property).1)] with k hk
  exact Signal.from_prime_values (V k) hn fun p hp hd =>
    hk ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩⟩

theorem Moving.phase (h : Moving P V) (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (ψ : ∀ k, G k →* Circle) :
    Signal.TendsOne (planeData P N hn ht (fun k => (ψ k).comp (V k))) := by
  intro n hp
  change Tendsto (fun k => phaseAt ((ψ k).comp (V k)) n) P (𝓝 1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.integer n hp] with k hk
  simp only [phaseAt,MonoidHom.comp_apply,hk,map_one,Circle.coe_one]

theorem Structure.uniform_moving (h : Structure) {L : Eight → Lattice} (hL : Separate L)
    {Q : ℕ} [NeZero Q] (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (hv : Moving P V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in (P : Filter ι), ∀ r : Plane Q, ∀ ψ : Eight → G k →* Circle,
      ‖error L r (N k) (fun j => (ψ j).comp (V k))‖ < ε := by
  refine eventually_all.mpr fun r => ?_
  refine eventually_all_tests (X := fun k => Eight → G k →* Circle)
    (fun k ψ => ‖error L r (N k) (fun j => (ψ j).comp (V k))‖ < ε) ?_
  intro ψ
  have hh := h.moving hL r hn ht (fun k j => (ψ k j).comp (V k))
    (fun j => hv.phase hn ht (fun k => ψ k j))
  simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hh ε he

end Pythagorean.Cube

