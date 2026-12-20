module

public import New.Zeta.FixedPrime.Polygon
public import New.Zeta.FixedPrime.MoveDigits

@[expose] public section

open Function Set Discrete CatZeroCone NumberField ModP ModP.DigitProfile Module
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone.SplittingHoms.IsFrobenius

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ ι : Type} [CommRing Λ]
  [Fintype κ] [Fintype ι] {Φ : SplittingHoms L Λ κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {φ : Equiv.Perm κ}
  {V : SampleSpace → Λ} {n N top : ℕ} {f : κ → ℝ → ℕ} {a : ι → κ → DigitProfile}
  {t : ι → ℝ} {hf : ∀ k, Measurable (f k)}

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)

local notation "β(" y ", " x ")" => 𝔭.pairing.pair y x

theorem exists_localPrimeSide_add_profileMass_le (h : Φ.IsFrobenius 𝔭 φ)
    (hN : n * (𝔭.p.log top + 1) = N) (hV : UniformMod (𝔭.p ^ (N + N)) V)
    (sum_eq : ∑ i, a i = fun k => ofCount (f k) (hf k)) (one_le : 1 ≤ top)
    (ht : ∀ i, t i ∈ Icc (1 : ℝ) top)
    (inside : ∀ i k, (a i k).IsSupportedIn (window n (t i) (min top (𝔭.p * t i)))) :
    ∃ u : κ → DigitProfile, u ≤ ((N : ℝ≥0) * top) • (fun _ => window N top (𝔭.p * top)) ∧
      localPrimeSide φ 𝔭.p top f + profileMass u ≤ ∑ i, β(ζ (a i) V, ζ u V) := by
  let σ := slope hf top φ 𝔭.p
  let Ψ := polygon σ N 1 top
  let u := polygon σ N top (𝔭.p * top)
  refine ⟨u, fun k => (isSupportedIn_polygon k).le_smul (polygon_le φ 𝔭.p k), ?_⟩
  have low (i k) : (a i k).IsSupportedIn (window n 1 top) :=
    (inside i k).mono le_rfl (ht i).1 (min_le_left ..)
  have piece (i) : profileInner (a i) Ψ ≤ β(ζ (a i) V, ζ u V) := by
    let c := polygon σ N (t i) (𝔭.p * t i)
    have period (k) : (a i k).IsSupportedIn (window N (t i) (𝔭.p * t i)) :=
      (inside i k).mono (by lia) le_rfl (min_le_right ..)
    have t_pos : 0 < t i := one_pos.trans_le (ht i).1
    have fills := isPeriodSum_period 𝔭.prime_p t_pos N
    calc _ = profileInner (a i) c := profileInner_congr fun k j μ ne => by
          simp [Ψ, c, polygon_apply, (low i k).mem_box ne, (period k).mem_box ne, -mem_Ioc]
      _ = ⟪ζ (a i) V, ζ c V⟫ := (fills.inner_digitPoint_eq_profileInner
          period isSupportedIn_polygon (hV.pow_mono le_self_add)).symm
      _ ≤ β(ζ (a i) V, ζ c V) := 𝔭.pairing.inner_le_pairing ..
      _ ≤ β(ζ (a i) V, ζ u V) := h.pairing_polygon_le (σ := σ) (n := N) t_pos
          (fun _ _ _ => slope_le_self φ 𝔭.p) (fun _ _ _ => slope_div_le φ 𝔭.p) (ht i).2 hV
          (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite)
  have count (k) : ((∑ i, a i) k).IsSupportedIn (window n 1 top) :=
    isSupportedIn_sum (fun i _ => low i) k
  calc localPrimeSide φ 𝔭.p top f + profileMass u
    _ ≤ profileInner (∑ i, a i) Ψ := by
        rw [sum_eq] at count ⊢
        exact localPrimeSide_add_profileMass_le count φ 𝔭.p one_le hN
    _ = ∑ i, profileInner (a i) Ψ := profileInner_sum_left ⟨one_pos, count⟩
    _ ≤ ∑ i, β(ζ (a i) V, ζ u V) := by grw [piece]

end FiltrationCone.SplittingHoms.IsFrobenius
