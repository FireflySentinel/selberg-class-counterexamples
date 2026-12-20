module

public import Lib.NumberField.House.Bounds
public import Lib.PowerSeries.Majorant
public import New.Model.Adelic.LocalPairing
public import New.Foundations.Sections.HarderNarasimhan

@[expose] public section

open PowerSeries Finset NumberField IsDedekindDomain ParabolicBundle Matrix ValuedModule RankModule
  RealFiltration
open scoped NNReal House

noncomputable section

variable {K ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] {M : RankModule K}
  {x : K} {e E n : ℕ}

local notation "row[" g ", " n "]" => Matrix.of fun (_ : Unit) k => coeff n (g k)

namespace ParabolicBundle

omit [NumberField K] in

theorem IsSaturatedAt.jetRow_map_mulMatrix {Γ : ∀ e, M.Sub (Fin e)} (saturated : IsSaturatedAt Γ x)
    (he : e + 1 + n = E) : let S := (Γ _).map (mulMatrix (localParameter (.some x) ^ n) (e + 1) E)
    (∀ j < n, jetRow (.some x) E j ∈ S.hom ⊥) ∧
      S.mapSup (jetRow (.some x) E n) ⊥ = (Γ (e + 1)).valuesAt x ∧
      S.infComap (jetRow (.some x) E n) ⊥ =
        (Γ e).map (mulMatrix (localParameter (.some x) ^ (n + 1)) e E) := by
  let i := mulMatrix (localParameter (.some x) ^ n) (e + 1) E
  have value : jetRow (.some x) E n * i = jetRow (.some x) (e + 1) 0 := by
    simp [i, jetRow_mul_mulMatrix _ he]
  refine ⟨fun j lt => Sub.map_le_iff_mem_hom.1 ?_, ?_, ?_⟩
  · simp [Sub.map_map, jetRow_mul_mulMatrix _ he, lt.not_ge]
  · rw [← Sub.map, Sub.map_map, value]
  calc _ = ((Γ _).infKer (jetRow (.some x) (e + 1) 0)).map i :=
        value ▸ Sub.infComap_map ..
    _ = (Γ e).map (i * mulMatrix (localParameter (.some x)) e (e + 1)) := by
        rw [infKer_jetRow_zero_eq_map_comap, Sub.map_map, saturated]
    _ = _ := by rw [mulMatrix_mul_mulMatrix (isHomogeneous_localParameter _), pow_succ]

structure IsSmallOnDisc (b : κ → (𝓞 K)[X,Y]) (p : OnePoint K) (r : ℝ≥0) (w : κ → ℝ)
    (g : κ → (𝓞 K)⟦X⟧) : Prop where
  pos : 0 < r
  exists_disc : ∃ (x : Fin 2 → K⟦X⟧) (V : K⟦X⟧), ((localParameter p).aeval x).order = 1 ∧
    constantCoeff (V * (localUnit p).aeval x) ≠ 0 ∧
      ∀ k, (b k).aeval x = V * (g k).map (algebraMap _ K)
  sizeLE k : SizeLE r (g k) (Real.exp (w k))

theorem IsSmallOnDisc.exists_sub_smul_jetRow_mem {b : κ → (𝓞 K)[X,Y]} {p r w g}
    (small : IsSmallOnDisc b p r w g) (hb : ∀ k, IsSection E (b k)) {A : Matrix κ (Fin E) K}
    (right : (coeffMatrix E b).mapAlgebraMap K * A = 1) (lt : n < E)
    {H : Submodule K (Matrix Unit (Fin E) K)} (lower : ∀ i < n, jetRow p E i ∈ H) :
    ∃ τ ≠ (0 : K), row[g, n].mapAlgebraMap K * A - τ • jetRow p E n ∈ H := by
  obtain ⟨x, V, param, ne, eq⟩ := small.exists_disc
  set l := (localParameter p).aeval x
  set m := (localUnit p).aeval x
  simp only [map_mul, mul_ne_zero_iff] at ne
  let φ (_ : Unit) := coeff n ∘ₗ LinearMap.mulLeft K V⁻¹ ∘ₗ (MvPolynomial.aeval x).toLinearMap
  have row : row[g, n].mapAlgebraMap K = formRows φ E * (coeffMatrix E b).mapAlgebraMap K := by
    have coeffs : (coeffMatrix E b).mapAlgebraMap K =
        coeffMatrix E fun k => (b k).map (algebraMap _ K) :=
      Matrix.ext (by simp [coeffMatrix, map_jetAt])
    rw [coeffs, formRows_mul_coeffMatrix _ fun k => (hb k).imp fun _ => .imp_right (·.map _)]
    ext
    simp [φ, MvPolynomial.aeval_map_algebraMap, eq, ← mul_assoc, PowerSeries.inv_mul_cancel, ne]
  let τ (j : ℕ) := (V⁻¹ * l ^ j * m ^ (E - 1 - j)).coeff n
  have taylor : formRows φ E = ∑ j : Fin E, τ j • jetRow p E j := by
    simpa [φ, τ, l, mul_assoc] using formRows_eq_sum p (φ ())
  have order (j : ℕ) : (V⁻¹ * l ^ j * m ^ (E - 1 - j)).order = j := by
    simp [order_mul, order_pow, param, order_zero_of_isUnit, isUnit_iff_constantCoeff, ne]
  refine ⟨τ n, (order_eq_nat.1 (order n)).1, ?_⟩
  rw [row, Matrix.mul_assoc, right, Matrix.mul_one, taylor,
    ← sum_erase_add _ _ (mem_univ ⟨n, lt⟩), add_sub_cancel_right]
  refine sum_mem fun j hj => ?_
  obtain lt | gt := (Fin.val_ne_of_ne (ne_of_mem_erase hj)).lt_or_gt
  · exact H.smul_mem _ (lower j lt)
  · simp [τ, (order_eq_nat.1 (order j)).2 n gt]

omit [NumberField K] in

theorem exists_forall_jetRow_eq (ν : ι ↪ OnePoint K) {m : ι → ℕ} (few : ∑ v, m v ≤ E)
    (y : ι → ℕ → Unit → M.Carrier) :
    ∃ x, ∀ v, ∀ j < m v, (jetRow (ν v) E j).onTuples x = y v j := by
  classical
  obtain ⟨g, inverse⟩ := exists_jointJetMatrix_mul_eq_one ν few
  let x := g.onTuples fun c => y c.1 c.2 ()
  have jets : (jointJetMatrix ν m E).onTuples x = fun c => y c.1 c.2 () := by
    rw [← onTuples_mul, inverse, onTuples_one]
  exact ⟨x, fun v j lt => funext fun _ => congrFun jets ⟨v, j, lt⟩⟩

end ParabolicBundle

namespace AdelicModel

variable (𝒜 : AdelicModel K)

theorem sum_sub_le_adelicDeg_top (l : κ → ℝ) (s θ) :
    ∑ k, (𝒜.adelicDeg s 0 θ (⊤ : 𝒜.M.Sub Unit) + l k - 1) ≤ 𝒜.adelicDeg s l θ ⊤ := by
  classical
  let χ (u) := 𝒜.adelicDeg s u θ (⊤ : 𝒜.M.Sub Unit)
  let S (I : Finset κ) : 𝒜.M.Sub κ := .box fun k => if k ∈ I then ⊤ else ⊥
  have mem_S {I y} : y ∈ S I ↔ ∀ j ∉ I, y j = 0 :=
    Sub.mem_box.trans <| forall_congr' fun j => by split_ifs <;> simp [*]
  let σ (I : Finset κ) (k) := if k ∈ I then l k else l k - 1
  let f (I) := 𝒜.adelicDeg s (σ I) θ (S I)
  suffices ∀ I, ∑ k ∈ I, (χ 0 + l k - 1) ≤ f I by simpa [f, S, σ] using this univ
  refine Finset.induction (by simp [f, S]) fun k I hk ih => ?_
  let t := replicateCol Unit ((1 : Matrix κ κ (𝓞 K)) · k)
  have t_apply (x : Unit → 𝒜.M.Carrier) : (t.mapAlgebraMap K).onTuples x = Pi.single k (x ()) := by
    simp [t, funext_iff, onTuples_apply, Matrix.one_apply, Pi.single_apply]
  have image : Sub.mapSup ⊤ (t.mapAlgebraMap K) (S I) = S (insert k I) := by
    ext y
    simp only [Sub.mem_mapSup, t_apply, mem_S]
    exact ⟨by aesop, fun _ =>
      ⟨fun _ => y k, by simp, y - Pi.single k (y k), by grind [Pi.sub_apply], by simp⟩⟩
  have preimage : Sub.infComap ⊤ (t.mapAlgebraMap K) (S I) = ⊥ := bot_unique fun x hx =>
    Sub.mem_bot.2 <| funext fun _ => by
      simpa [t_apply] using mem_S.1 (Sub.mem_infComap.1 hx).2 k hk
  have radii (j) :
      ∑ i, house (t j i : K) * (l k - 1).exp + (σ I j).exp ≤ (σ (insert k I) j).exp := by
    obtain rfl | ne := eq_or_ne j k
    · suffices (l j - 1).exp + (l j - 1).exp ≤ (l j).exp by simpa [t, σ, house, hk]
      grw [← mul_two, Real.exp_one_gt_two, ← Real.exp_add, sub_add_cancel]
    · simp [t, σ, house, ne]
  have mem : IsDefinableFrom 𝒜.steps (S I) :=
    .box fun k => iteInduction (fun _ => .top) fun _ => .bot
  have slope : χ (fun _ => l k - 1) + f I ≤ f (insert k I) := by
    simpa only [image, preimage, adelicDeg_bot, zero_add] using
      𝒜.slope_inequality .top mem radii fun i _ => (𝒜.lattices i).mem_reesHom_self
  have line : χ 0 + l k - 1 = χ fun _ => l k - 1 := by
    simp [χ, adelicDeg, boxDeg_const .top]
    ring
  grw [sum_insert hk, line, ih, slope]

variable {b : κ → (𝓞 K)[X,Y]} (hb : ∀ k, IsSection E (b k)) (card : Fintype.card κ = E)
  {A : Matrix κ (Fin E) K} (right : (coeffMatrix E b).mapAlgebraMap K * A = 1) {w : κ → ℝ}
  {s : Finset (HeightOneSpectrum (𝓞 K))} {θ ζ : HeightOneSpectrum (𝓞 K) → 𝒜.M.Filtration}

include hb card right

local notation "deg'" S:max =>
  AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A S)

theorem slope_inequality_jetRow {p g} {r : ℝ≥0} {β : ℝ} (small : IsSmallOnDisc b p r (w · + β) g)
    (lt : n < E) {S U} (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    (lower : ∀ i < n, jetRow p E i ∈ S.hom U)
    (maps : ∀ i ∈ s, row[g, n] ∈ (𝒜.lattices i).reesHom (S.map A) (θ i) (ζ i)) :
    letI V := S.mapSup (jetRow p E n) U
    deg' S + 𝒜.adelicDeg s 0 ζ U ≤ deg' (S.infComap (jetRow p E n) U) + 𝒜.adelicDeg s 0 ζ V +
      (β - n * Real.log r) * (dim V - dim U) + 1 := by
  let ℓ := row[g, n].mapAlgebraMap K
  obtain ⟨τ, ne, multiple⟩ := small.exists_sub_smul_jetRow_mem hb right lt lower
  have image : (S.map A).mapSup ℓ U = S.mapSup (jetRow p E n) U := by
    rw [Sub.mapSup_eq, Sub.map_map, ← Sub.mapSup_eq, Sub.mapSup_eq_of_sub_mem_hom multiple,
      Sub.mapSup_smul_of_isUnit ne.isUnit]
  have preimage : (S.map A).infComap ℓ U = (S.infComap (jetRow p E n) U).map A := by
    rw [Sub.infComap_map, Sub.infComap_eq_of_sub_mem_hom multiple,
      Sub.infComap_smul_of_isUnit ne.isUnit]
  let β' := β - n * Real.log r
  have r_pos : (0 : ℝ) < r := small.pos
  have E_pos : (0 : ℝ) < E := mod_cast n.zero_lt_of_lt lt
  have cauchy (k) : house ((g k).coeff n : K) ≤ Real.exp (w k + β') := by
    rw [← add_sub_assoc, Real.exp_sub, Real.exp_nat_mul, Real.exp_log r_pos,
      le_div_iff₀ (by positivity)]
    exact (small.sizeLE k).coeff_le n
  have norm_le := calc ∑ k, house ((g k).coeff n : K) * Real.exp (-w k - Real.log E)
    _ ≤ ∑ _ : κ, Real.exp β' / E := sum_le_sum fun k _ => by
        grw [cauchy]
        simp [Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_log E_pos, field]
    _ = Real.exp β' := by simp [card, field]
  simpa only [image, preimage, ℓ] using
    𝒜.slope_inequality_row (hS.map _) hU (by simpa using norm_le) maps

theorem adelicDeg_top_add_sum_le {ν : ι ↪ OnePoint K} {r : ι → ℝ≥0} {β : ι → ℝ}
    (discs : ∀ v, ∃ g, IsSmallOnDisc b (ν v) (r v) (w · + β v) g) {U : ι → ℕ → 𝒜.M.Sub Unit}
    (hU : ∀ v j, IsDefinableFrom 𝒜.steps (U v j)) (mono : ∀ v, Monotone (U v)) {m : ι → ℕ}
    (few : ∑ v, m v ≤ E) :
    let χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 θ
    let gain (v) (j : ℕ) := χ (U v j) - (β v - j * Real.log (r v)) * (1 - dim (U v j))
    deg' ⊤ + ∑ v, ∑ j ∈ range (m v), gain v j ≤
      deg' ((Sub.box fun c => U c.1 c.2).comap (jointJetMatrix ν m E)) +
        (∑ v, m v :) * (χ ⊤ + 1) := by
  classical
  intro χ gain
  obtain ⟨D, rfl⟩ : ∃ D : Multiset ι, (D.count ·) = m :=
    ⟨∑ v, .replicate (m v) v, by simp [Multiset.count_sum', Multiset.count_replicate]⟩
  let S (D : Multiset ι) := (Sub.box fun c => U c.1 c.2).comap (jointJetMatrix ν (D.count ·) E)
  have mem_S {D x} : x ∈ S D ↔ ∀ v, ∀ j < D.count v, (jetRow (ν v) E j).onTuples x ∈ U v j := by
    simp only [S, Sub.mem_comap, Sub.mem_box, Sigma.forall, Fin.forall_iff]
    rfl
  rw [Multiset.sum_count_eq_card (by simp)]
  change _ ≤ deg' (S D) + _
  induction D using Multiset.induction_on with
  | empty => simp [show S 0 = ⊤ from top_unique fun _ _ => mem_S.2 (by simp)]
  | cons v D ih =>
    let n := D.count v
    let jet := jetRow (ν v) E n
    have orders {u j} : j < (v ::ₘ D).count u ↔ j < D.count u ∨ u = v ∧ j = n := by
      grind [Multiset.count_cons]
    have preimage : (S D).infComap jet (U v n) = S (v ::ₘ D) := by
      simp [Sub.ext_iff, mem_S, orders, or_imp, forall_and, jet]
    have image : (S D).mapSup jet (U v n) = ⊤ := top_unique fun y _ => by
      obtain ⟨x, jets⟩ := exists_forall_jetRow_eq ν few fun u j => if j < D.count u then 0 else y
      have mem : x ∈ S D := mem_S.2 fun u j lt => by simp [jets, orders, lt]
      exact Sub.mem_mapSup.2 ⟨x, mem, 0, zero_mem _, by simp [jet, jets, n]⟩
    have lower (j) (lt : j < n) : jetRow (ν v) E j ∈ (S D).hom (U v n) :=
      Sub.mem_hom.2 fun x hx => mono v lt.le (mem_S.1 hx v j lt)
    have lt : D.card < E := by simpa using few
    obtain ⟨g, small⟩ := discs v
    have slope : deg' (S D) + χ (U v n) ≤ deg' (S (v ::ₘ D)) + χ ⊤ +
        (β v - n * Real.log (r v)) * (dim (⊤ : 𝒜.M.Sub Unit) - dim (U v n)) + 1 := by
      rw [← image, ← preimage]
      exact 𝒜.slope_inequality_jetRow hb card right small ((D.count_le_card v).trans_lt lt)
        (.comap (.box fun _ => hU ..) _) (hU v n) lower fun i _ => (𝒜.lattices i).mem_reesHom_self
    rw [dim, 𝒜.M.val_top_unit] at slope
    have next : ∑ u, ∑ j ∈ range ((v ::ₘ D).count u), gain u j =
        ∑ u, ∑ j ∈ range (D.count u), gain u j + gain v n := by
      simp [n, Multiset.count_cons, sum_range_add, sum_add_distrib, apply_ite range,
        apply_ite Finset.sum, ite_apply]
    rw [next, Multiset.card_cons, Nat.cast_succ]
    linear_combination ih (by simpa using lt.le) + slope

variable {ν : ι ↪ OnePoint K} {z : ι → 𝒜.M.Filtration} {R a : ι → ℕ}
  (jumps : ∀ v, (z v).HasIntegerJumps (R v))
  (stepsIn : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒜.steps U})
  (le : ∀ v, R v ≤ a v) (hE : E = ∑ v, a v + ∑ v, R v) {r : ι → ℝ≥0}
  (nodes : ∀ v, ∃ g, IsSmallOnDisc b (ν v) (r v) (w · + (a v - 1 / 2) * Real.log (r v)) g)
include jumps stepsIn le hE nodes

local notation "Γ" => parabolicSections ν z (a ·)
local notation "ρ" => ((∑ v, R v : ℕ) : ℝ)

theorem sub_adelicDeg_sections_le :
    ρ * 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit) - deg' (Γ E) ≤
      ∑ v, (𝒜.height (z v) - 𝒜.lattices.pair s ((z v).shift (R v)) θ -
        Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)) + ∑ k, w k + E * (2 + Real.log E) := by
  classical
  let χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 θ
  let U (v) (j : ℕ) := (z v).step (a v - j)
  let m (v) := a v + R v
  have sum_eq : ∑ v, m v = E := sum_add_distrib.trans hE.symm
  let rate (v) (j : ℕ) := (a v - 1 / 2) * Real.log (r v) - j * Real.log (r v)
  let gain (v j) := χ (U v j) - rate v j * (1 - dim (U v j))
  have imposed : deg' ⊤ + ∑ v, ∑ j ∈ range (m v), gain v j ≤ deg' (Γ E) + E * (χ ⊤ + 1) := by
    rw [parabolicSections_eq_comap (m := m) fun v => (jumps v).isBounded.top _ (by simp [m])]
    simpa only [sum_eq] using 𝒜.adelicDeg_top_add_sum_le hb card right nodes (U := U)
      (fun _ _ => stepsIn _ _) (fun v _ _ _ => (z v).antitone_step (by gcongr)) sum_eq.le
  have onto : Sub.map A (⊤ : 𝒜.M.Sub _) = ⊤ := Sub.map_top_of_mul_eq_one <|
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [card])).1 right
  have whole : E * χ ⊤ - ∑ k, w k - E * (1 + Real.log E) ≤ deg' ⊤ := by
    grw [onto, ← 𝒜.sum_sub_le_adelicDeg_top]
    simp [card, sum_add_distrib]
    linarith
  let degW := 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit)
  let term (v) := 𝒜.height (z v) - 𝒜.lattices.pair s ((z v).shift (R v)) θ -
    Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)
  have node (v) : ∑ j ∈ range (m v), gain v j = R v * degW - term v := by
    have rates (n : ℕ) : ∑ j ∈ range n, rate v j = n * (a v - n / 2) * Real.log (r v) := by
      induction n <;> simp [sum_range_succ, *]
      ring
    have split (j) : gain v j =
        χ (U v j) + (a v - j - 1 / 2) * Real.log (r v) * dim (U v j) - rate v j := by ring
    rw [funext split, sum_sub_distrib, rates, 𝒜.sum_adelicDeg_step (jumps v) (le v), Nat.cast_add]
    ring
  have gains : ∑ v, ∑ j ∈ range (m v), gain v j = ρ * degW - ∑ v, term v := by
    simp [node, ← sum_mul]
  linear_combination whole + imposed - gains

local notation "y" => BundleFiltration.fibre (harderNarasimhanFiltration ν z) x

theorem capacity_bound (off : ↑x ∉ Set.range ν)
    {r₀ : ℝ≥0} {d : _ → ℝ} {γ g} (capacity : γ = Real.log r₀ + ∑ i ∈ s, i.normalizedLogNorm * d i)
    (small : IsSmallOnDisc b x r₀ (w · + (ρ - 1 / 2) * γ) g)
    (maps : ∀ e n : ℕ, e + 1 + n = E → ∀ i ∈ s, row[g, n] ∈ (𝒜.lattices i).reesHom
      (((Γ _).map (mulMatrix (localParameter (.some x) ^ n) (e + 1) E)).map A) (θ i)
      ((ζ i).shift (-(n * d i)))) :
    letI β (q : 𝒜.M.Filtration) (c) := 𝒜.lattices.pair s (q.shift c)
    𝒜.height y - β y ρ ζ ≤
      ∑ v, (𝒜.height (z v) - β (z v) (R v) θ - Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)) -
      γ / 2 * (‖y‖ ^ 2 - ρ ^ 2) + ∑ k, w k + E * (3 + Real.log E) := by
  have saturated : IsSaturatedAt Γ x := isSaturatedAt_parabolicSections off
  let S (e) := (Γ e).map (mulMatrix (localParameter (.some x) ^ (E - e)) e E)
  let δ (e) := deg' (S e)
  let rate (e : ℕ) := ((∑ v, a v :) - e - 1 / 2) * -γ
  let V (e : ℕ) := (y).step ((∑ v, a v :) - e)
  let χ (e) := 𝒜.adelicDeg s 0 ζ (V e) + rate e * dim (V e)
  have step (e) (he : e ∈ range E) : δ (e + 1) - δ e ≤ χ e + 1 := by
    obtain ⟨n, he⟩ : ∃ n, e + 1 + n = E := Nat.le.dest (mem_range.1 he)
    have orders : E - (e + 1) = n ∧ E - e = n + 1 := by omega
    have values : V e = (Γ (e + 1)).valuesAt x :=
      step_fibre_harderNarasimhanFiltration_of_notMem (fun v => (jumps v).mono (le v)) off e
    let jet := jetRow (.some x) E
    obtain ⟨lower, image, kernel⟩ : (∀ j < n, jet j ∈ (S (e + 1)).hom ⊥) ∧
        (S (e + 1)).mapSup (jet n) ⊥ = V e ∧ (S (e + 1)).infComap (jet n) ⊥ = S e := by
      simpa only [S, orders, values] using saturated.jetRow_map_mulMatrix he
    let ζ' (i) := (ζ i).shift (-(n * d i))
    have slope : δ (e + 1) ≤ deg' (S e) + 𝒜.adelicDeg s 0 ζ' (V e) +
        ((ρ - 1 / 2) * γ - n * Real.log r₀) * dim (V e) + 1 := by
      rw [← image, ← kernel]
      simpa only [adelicDeg_bot, dim_bot, add_zero, sub_zero] using
        𝒜.slope_inequality_jetRow hb card right small (by omega)
          ((isDefinableFrom_parabolicSections stepsIn).map _) .bot lower
          (by simpa only [S, orders] using maps e n he)
    have unshift : 𝒜.adelicDeg s 0 ζ' (V e) =
        𝒜.adelicDeg s 0 ζ (V e) - n * (γ - Real.log r₀) * dim (V e) := by
      simp [ζ', adelicDeg, GlobalLattices.pair_indicator_shift_neg, capacity, mul_sum,
        mul_left_comm, add_sub_assoc]
    have rate_eq : (ρ - 1 / 2 - n) * γ = rate e := by
      linear_combination -γ * (mod_cast he.trans hE : (e + 1 + n : ℝ) = (∑ v, a v :) + ρ)
    linear_combination slope + unshift + dim (V e) * rate_eq
  have at_point := calc deg' (Γ E)
    _ = δ E - δ 0 := by simp [δ, S, mulMatrix_one, Subsingleton.elim (Γ 0) ⊥]
    _ = ∑ e ∈ range E, (δ (e + 1) - δ e) := (sum_range_sub δ E).symm
    _ ≤ ∑ e ∈ range E, χ e + E := by simpa [sum_add_distrib] using sum_le_sum step
  let degW := 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit)
  have steps : ∑ e ∈ range E, χ e = 𝒜.lattices.pair s ((y).shift ρ) ζ - 𝒜.height y +
      ρ * degW + -γ / 2 * (‖y‖ ^ 2 - ρ ^ 2) := by
    rw [← 𝒜.sum_adelicDeg_step (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps x)
      (sum_le_sum fun v _ => le v), ← hE]
  have at_nodes : ρ * degW - deg' (Γ E) ≤
      ∑ v, (𝒜.height (z v) - 𝒜.lattices.pair s ((z v).shift (R v)) θ -
        Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)) + ∑ k, w k + E * (2 + Real.log E) :=
    𝒜.sub_adelicDeg_sections_le hb card right jumps stepsIn le hE nodes
  linear_combination at_point + steps + at_nodes

end AdelicModel
