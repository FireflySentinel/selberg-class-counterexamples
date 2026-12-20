module

public import Lib.Polynomial.ProjectiveLine.HermiteTrace
public import New.Zeta.HeightUpperBound.Jets
public import New.Zeta.HeightUpperBound.Tents

@[expose] public section

open Filter Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
open ParabolicBundle DigitProfile Mellin
open scoped NNReal RealInnerProductSpace House

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {β : Type} [Fintype β]
  {S : HeightBoundParameters L} {C : ℝ≥0}

theorem exists_heightLEMainTerm_of_jet [IsGalois ℚ L] (X : FiltrationCone L) {α : 𝓞 L}
    (hα : Injective fun τ : Gal(L/ℚ) => τ • α) : ∃ K : ℝ≥0,
    ∀ {S : HeightBoundParameters L} {C : ℝ≥0} {β : Type} [Fintype β] {m r : ℕ}
      {σ : ℕ → DigitProfile} {q ρ : ℝ}, Antitone σ → σ m = 0 →
      Module.finrank ℚ L * m ≤ r + 1 → K ^ m * q ≤ ρ →
      S.HeightLEMainTerm X C (fun k : β × Fin (r + 1) => σ k.2) (jet (.some α) '' houseBall ρ ⊥) →
      S.HeightLEMainTerm X C (fun k : β × Fin (r + 1) => σ k.2) (houseBall q) := by
  obtain ⟨K, hermite⟩ := exists_bounded_hermite_interpolation hα
  refine ⟨K, fun {S C β _ m r σ q ρ} anti zero degree_le room h => ?_⟩
  classical
  refine ⟨h.le_support, fun V small detached => ?_⟩
  have le : m ≤ r + 1 := (Nat.le_mul_of_pos_left m Module.finrank_pos).trans degree_le
  let low : β × Fin m ↪ β × Fin (r + 1) := .prodMap (.refl β) (Fin.castLEEmb le)
  have off (k) (hk : k ∉ range low) : σ k.2 = 0 := by
    have large : m ≤ k.2 := not_lt.1 fun lt => hk ⟨(k.1, ⟨k.2, lt⟩), rfl⟩
    exact le_antisymm ((anti large).trans_eq zero) zero_le
  obtain ⟨T, det_ne, triangular, interpolate⟩ := hermite m
  choose Z degree_lt short jets using interpolate
  let block (x : β × Fin (r + 1) → 𝓞 L) (i : β) (l : Fin m) := x (low (i, l))
  let A (x) (k : β × Fin (r + 1)) := (Z (block x k.1)).coeff k.2
  let J (x) : β × Fin (r + 1) → 𝓞 L := jet (.some α) (A x)
  have isLocal : DependsOnFinite (J ∘ V) := detached.dependsOnFinite.comp J
  have J_eq (x i) (k : Fin m) := calc J x (low (i, k))
    _ = (Polynomial.taylor α (Z (block x i))).coeff k :=
        jet_coeff α (fun _ => by grw [degree_lt, degree_le]) i (k.castLE le)
    _ = T.mulVec (block x i) k := jets _ k
  let B := (1 : Matrix β β (𝓞 L)).kronecker T
  have graded : DependsOnHeavier B.toLin' (fun k => σ k.2) fun k => σ k.2 := fun k l ne =>
    anti (not_lt.1 fun lt => ne (by simp [B, triangular lt]))
  have same := calc X.digitPoint (fun k => σ k.2) (J ∘ V)
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => J (V o) ∘ low :=
        (X.digitPoint_comp low isLocal off).symm
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => B.toLin' (V o ∘ low) :=
        congrArg _ <| funext₂ fun o k => (J_eq (V o) k.1 k.2).trans <| by
          simp [B, block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => V o ∘ low :=
        X.digitPoint_linearMap (detached.dependsOnFinite.comp (· ∘ low))
          (by simp [B, Matrix.det_kronecker, det_ne]) graded
    _ = digitPoint (fun k => σ k.2) V := X.digitPoint_comp low detached.dependsOnFinite off
  have norm_le (o i) : ‖block (V o) i‖ ≤ q :=
    (pi_norm_le_iff_of_nonneg ((house_nonneg _).trans (small o (i, 0)).1)).2 fun _ => (small o _).1
  have mem (o) : J (V o) ∈ jet (.some α) '' houseBall ρ ⊥ :=
    ⟨_, fun k => (short ..).imp_left fun le => le.trans (by grw [norm_le, room]), rfl⟩
  have full : HasFullNorm X (fun k => σ k.2) (J ∘ V) := detached.of_norm_eq isLocal congr(‖$same‖)
  rw [← same]
  exact h.nearHeightLEOn (J ∘ V) mem full

theorem HeightBoundParameters.HeightLEMainTerm.of_low_orders {e n : ℕ}
    {σ : ℕ → DigitProfile} {w : DigitProfile}
    (h : S.HeightLEMainTerm X C (fun k : β × Fin (e * n + 1) => σ k.2)
      (houseBall (S.cubeSide 3)))
    (pos : 0 < n) (indicator : ∀ j μ, w j μ = 0 ∨ w j μ = 1)
    (inside : ∀ l j μ, w j μ = 0 → σ l j μ = 0) (low : ∀ l < n, w ≤ σ l) :
    S.HeightLEMainTerm X (5 * ((e + 1) * C)) (fun _ : β × Fin (e * n + 1) => w)
      (houseBall (S.cubeSide 2)) := by
  let start (i : ℕ) := Fin.ofNat (e * n + 1) (i * n)
  have shifted (i) : S.HeightLEMainTerm X C (fun k : β × Fin (e * n + 1) => σ (k.2 - start i).1)
      (houseBall (S.cubeSide 3)) :=
    let move := Equiv.prodCongr (.refl β) (.addRight (start i))
    h.of_comp move.toEmbedding (eq := by simp [move])
      (off := fun k off => absurd (move.surjective k) off)
  have cover (l : Fin (e * n + 1)) : ∃ i < e + 1, (l - start i).1 < n := by
    obtain ⟨i, left, right⟩ : ∃ i, i * n ≤ l ∧ l < i * n + n :=
      ⟨l / n, Nat.div_mul_le_self .., Nat.lt_div_mul_add pos⟩
    have start_eq : (start i).1 = i * n := Nat.mod_eq_of_lt (by omega)
    refine ⟨i, by nlinarith [l.2], ?_⟩
    rw [Fin.sub_val_of_le (by omega)]
    omega
  exact_mod_cast heightLEMainTerm_of_cover le_rfl (fun i _ => shifted i) (fun _ => indicator)
    (fun _ _ _ => inside _) fun k j μ one =>
      (cover k.2).imp fun i => .imp_right fun lt => one.ge.trans (low _ lt j μ)

variable (X) [IsGalois ℚ L]

theorem exists_heightLEMainTerm_windowStack {q : ℝ} (hq : 3 ≤ q) : ∃ C : ℝ≥0,
    ∀ᶠ y : ℝ in atTop, ∀ S : HeightBoundParameters L, y ≤ S.Q → ∃ m > 0,
      ∀ {h : ℕ} {a : ℝ}, 4 * h ≤ S.n → S.ϖ = 2 * q * a →
      ∀ {γ : Type} [Fintype γ], m ∣ Fintype.card γ →
        S.HeightLEMainTerm X C (fun _ : γ => windowStack q a h) (houseBall (S.cubeSide 2)) := by
  let e := Module.finrank ℚ L * 4
  obtain ⟨A, on_integers⟩ := HeightBoundParameters.exists_heightLEMainTerm_windowStack_int X hq
  obtain ⟨m, lt_m⟩ := exists_nat_gt (4 * q)
  have m_pos : (0 : ℝ) < m := by linarith
  obtain ⟨α, hα, off⟩ := exists_injective_smul
    ((finite_range (negMarkedPoints L m)).preimage OnePoint.coe_injective.injOn)
  obtain ⟨B, on_jets⟩ := exists_heightLEMainTerm_jet X off (mod_cast m_pos) (e := e)
    (by grind [Module.finrank_pos]) A
  obtain ⟨K, of_jet⟩ := exists_heightLEMainTerm_of_jet X hα
  refine ⟨5 * ((e + 1) * B), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * q), eventually_ge_atTop ((4 * m) ^ e : ℝ),
    eventually_ge_atTop (K ^ 4 : ℝ)] with y q_le jets_le K_le S le_Q
  grw [le_Q] at q_le jets_le K_le
  refine ⟨2 ^ S.n * (e * S.n + 1), by positivity, ?_⟩
  intro h a hn ϖ_eq γ _ ⟨N, card_eq⟩
  let β := Fin (2 ^ S.n * N)
  let κ := β × Fin (e * S.n + 1)
  let ι : κ ≃ γ := Fintype.equivOfCardEq (by simp [κ, β, card_eq, mul_right_comm])
  let w := windowStack q a h
  have indicator (j μ) : w j μ = 0 ∨ w j μ = 1 := by grind [ofCount_apply]
  have priced {t} (le : t ≤ h) (J : Type) [Fintype J] :
      S.HeightLEMainTerm X A (fun _ : β × J => windowStack q a t) (houseBall (S.cubeSide 6) ⊥) :=
    on_integers q_le ϖ_eq (by omega) (by simp [β, mul_assoc])
  obtain ⟨Γ, stairs : Interlaced (w + Γ) Γ, Γ_le : Γ ≤ (S.n : ℝ≥0) • w,
      Γ_priced : S.HeightLEMainTerm X (S.n * A) (fun _ : κ => Γ) (houseBall (S.cubeSide 6) ⊥)⟩ :=
    S.exists_stairs_windowStack (ι := κ) (by linarith) (by omega) fun t lt => priced lt.le _
  have pos : 0 < a := pos_of_mul_pos_right (ϖ_eq ▸ NNReal.coe_pos.2 S.ϖ_pos) (by linarith)
  have inside (j μ) (ne : w j μ ≠ 0) : μ ∈ Icc (2 * S.ϖ / m : ℝ) S.ϖ := by
    have count : windowCount q h (μ / a) ≠ 0 := fun zero => ne (by simp [w, ofCount_apply, zero])
    obtain ⟨lower : a < μ, upper : μ ≤ 2 * q * a⟩ := support_windowCount (by linarith) pos count
    rw [ϖ_eq, mem_Icc, div_le_iff₀ m_pos]
    exact ⟨by nlinarith, upper⟩
  obtain ⟨σ, anti : Antitone σ, vanish : σ (4 * S.n) = 0,
      off_w : ∀ l j μ, w j μ = 0 → σ l j μ = 0, low : ∀ l < S.n, w ≤ σ l,
      jets : S.HeightLEMainTerm X B (fun k : κ => σ k.2)
        (jet (.some α) '' houseBall (S.cubeSide 4) ⊥)⟩ :=
    on_jets S indicator inside stairs Γ_le jets_le (priced le_rfl) Γ_priced
  have room : (K : ℝ) ^ (4 * S.n) * S.cubeSide 3 ≤ S.cubeSide 4 :=
    S.mul_cubeSide_le (by grw [pow_mul, K_le]) 3
  have falling : S.HeightLEMainTerm X B (fun k : κ => σ k.2) (houseBall (S.cubeSide 3)) :=
    of_jet anti vanish (by simp [e, mul_assoc]) room jets
  have all : S.HeightLEMainTerm X (5 * ((e + 1) * B)) (fun _ : κ => w) (houseBall (S.cubeSide 2)) :=
    falling.of_low_orders S.n_pos indicator off_w low
  exact all.of_comp ι.toEmbedding (eq := fun _ => rfl) (off := by simp)

end HeightUpperBound
