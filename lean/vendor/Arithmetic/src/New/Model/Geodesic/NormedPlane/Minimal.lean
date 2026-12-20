module

public import Lib.Convex.SecondOrder
public import New.Model.Geodesic.NormedPlane.Existence

@[expose] public section

open Filter Topology NumberField

namespace Tensor

variable {K : Type} [Field K] [NumberField K]

namespace Functional

variable (f : Functional (𝓞 K) Plane)

def IsMinimal : Prop := MinimalFor (·.dist = f.dist) (⇑) f

theorem exists_isMinimal : ∃ g : Functional (𝓞 K) Plane, g.dist = f.dist ∧ g.IsMinimal := by
  have closed : IsClosed {g : Functional (𝓞 K) Plane | g.dist = f.dist} :=
    isClosed_eq (by fun_prop) continuous_const
  have compact := isCompact_of_dist_le closed 0 fun p => ⟨_, fun _ eq => (congrFun₂ eq 0 p).le⟩
  obtain ⟨_, -, ⟨g, same : g.dist = f.dist, rfl⟩, minimal⟩ :=
    (compact.image continuous_induced_dom).exists_le_minimal ⟨f, rfl, rfl⟩
  exact ⟨g, same, rfl, fun h eq => minimal ⟨h, eq.trans same, rfl⟩⟩

end Functional

theorem GeodesicFunctional.rpow_le_comap_smul (F : GeodesicFunctional (𝓞 K)) {V} (y : V → Plane) (a)
    {t : ℝ} (ht : 1 ≤ t) : F.comap y a ^ t ≤ F.comap (t • y) a := by
  have pos : 0 < t := by linarith
  have rest : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
  have free : F.comap 0 a ≤ 1 := F.le_one_of_rel (a.push_const_isAsympRestriction_scalar_one 0)
  rw [← Real.le_rpow_inv_iff_of_pos (by bound) (by bound) pos]
  calc _ ≤ F.comap 0 a ^ (1 - t⁻¹) * F.comap (t • y) a ^ t⁻¹ := by
        simpa [pos.ne'] using F.comap_le_rpow_mul_rpow a 0 (t • y) rest (inv_pos.2 pos).le (by simp)
    _ ≤ _ := mul_le_of_le_one_left (by bound) (Real.rpow_le_one (by bound) free rest)

theorem Functional.IsMinimal.isHomogeneous {F : GeodesicFunctional (𝓞 K)} (minimal : F.IsMinimal) :
    F.IsHomogeneous := by
  refine ⟨fun y a (t : ℝ) pos => ?_⟩
  wlog large : 1 ≤ t generalizing y t
  · have back : F.comap y a = F.comap (t • y) a ^ t⁻¹ := by
      simpa [pos.ne'] using this (t • y) _ (inv_pos.2 pos) ((one_le_inv₀ pos).2 (by linarith))
    rw [back, Real.rpow_inv_rpow (nonneg ..) pos.ne']
  let g := F.magnify 0 (inv_pos.2 pos)
  have same : g.dist = F.dist := funext₂ fun p q => by
    simp [g, F.dist_eq_norm_sub, ← smul_sub, map_smul_eq_mul, abs_of_pos pos, pos.ne']
  have below : ⇑g ≤ F.toFunctional := fun b => by
    simpa [g, Pi.smul_def, pos.ne'] using F.rpow_le_comap_smul (t⁻¹ • ·) b large
  have eq : ⇑F.toFunctional = g := (minimal.le_of_le same below).antisymm below
  simpa [g, Function.comp_def, pos.ne'] using congrFun eq (a.push (t • y))

theorem HasNonTreeFunctional.exists_isCurved_isMinimal (h : HasNonTreeFunctional K) :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsMinimal := by
  obtain ⟨G⟩ := h.nonempty_geodesicFunctional
  obtain ⟨e, u, κ, independent, unit, expansion⟩ := G.norm.exists_tendsto_mul_sub G.norm_pos
  have pos : 0 < κ := G.curvature_pos (independent.ne_zero 0) unit expansion
  let A : Plane →ₗ[ℝ] Plane :=
    .coprod (.toSpanSingleton _ _ ((√κ)⁻¹ • e)) (.toSpanSingleton _ _ u)
  have axes (p : Plane) : A p = ((√κ)⁻¹ * p.1) • e + p.2 • u := by simp [A, smul_smul, mul_comm]
  have injective (p) (zero : A p = 0) : p = 0 := by
    simpa [Prod.ext_iff, pos.le, pos.ne'] using
      independent.eq_zero_of_pair ((axes p).symm.trans zero)
  obtain ⟨g, same, minimal⟩ := (G.comap A).exists_isMinimal
  let F : GeodesicFunctional (𝓞 K) :=
    { toFunctional := g
      norm := G.norm.comp A
      norm_pos p ne := G.norm_pos _ (mt (injective p) ne)
      dist_eq_norm_sub := by simp [same, G.dist_eq_norm_sub] }
  have square (x) : κ * ((√κ)⁻¹ * x) ^ 2 = x ^ 2 := by simp [mul_pow, pos.le, pos.ne']
  refine ⟨F, ⟨by simpa [F, axes], fun x => ?_⟩, minimal⟩
  simpa only [F, Seminorm.comp_apply, axes, square] using expansion ((√κ)⁻¹ * x)

end Tensor
