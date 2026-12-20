module

public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal Selberg.Automorphic.Cusp
open Selberg.Automorphic.Reduce
open Selberg.Automorphic.Eisenstein (Euc FinSB finMass)
open scoped SchwartzMap

namespace Selberg.Automorphic.RS

def shiftDom (c : ℂ) : Set ℂ := {s | 0 < s.re ∧ |s.im| < if c = 0 then 1 else |c.im|}

theorem shiftDom_bound_pos {c : ℂ} (hc : c.re = 0) : 0 < if c = 0 then (1 : ℝ) else |c.im| := by
  split_ifs with h
  · exact one_pos
  · refine abs_pos.mpr fun him => h (Complex.ext hc him)

theorem ofReal_mem_shiftDom {c : ℂ} (hc : c.re = 0) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ∈ shiftDom c :=
  ⟨by simpa using ht, by simpa using shiftDom_bound_pos hc⟩

theorem shift_ne {c : ℂ} (hc0 : c ≠ 0) {s : ℂ} (hs : s ∈ shiftDom c) :
    s + c ≠ 0 ∧ s + c ≠ 1 := by
  have hb := hs.2
  simp only [hc0, ↓reduceIte] at hb
  have him : (s + c).im ≠ 0 := by
    rw [Complex.add_im]
    intro h
    have : s.im = -c.im := by linarith
    rw [this, abs_neg] at hb
    exact lt_irrefl _ hb
  exact ⟨fun h => him (by rw [h, Complex.zero_im]), fun h => him (by rw [h, Complex.one_im])⟩

theorem shift_continuation {F : ℂ → ℂ} (hd : ∀ s, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ F s)
    {R : ℂ} (hres : Tendsto (fun s => (s - 1) * F s) (𝓝[≠] 1) (𝓝 R)) {c : ℂ} (hc : c.re = 0) :
    DifferentiableOn ℂ (fun s => F (s + c)) (shiftDom c \ {1}) ∧
    Tendsto (fun s => (s - 1) * F (s + c)) (𝓝[≠] 1) (𝓝 (if c = 0 then R else 0)) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [add_zero, ↓reduceIte]
    refine ⟨fun s hs => (hd s ?_ hs.2).differentiableWithinAt, hres⟩
    intro h0
    have := hs.1.1
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl _ this
  · simp only [hc0, ↓reduceIte]
    have hdiff : ∀ s ∈ shiftDom c, DifferentiableAt ℂ (fun s => F (s + c)) s := fun s hs => by
      obtain ⟨h0, h1⟩ := shift_ne hc0 hs
      exact (hd _ h0 h1).comp s ((differentiableAt_id).add_const c)
    refine ⟨fun s hs => (hdiff s hs.1).differentiableWithinAt, ?_⟩
    have h1 : (1 : ℂ) ∈ shiftDom c := by simpa using ofReal_mem_shiftDom hc one_pos
    have hcont := (hdiff 1 h1).continuousAt
    have h : Tendsto (fun s => (s - 1) * F (s + c)) (𝓝 1) (𝓝 ((1 - 1) * F (1 + c))) :=
      ((continuousAt_id.sub continuousAt_const).mul hcont).tendsto
    rw [sub_self, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds

variable {n : ℕ}

theorem rs_shift {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ φ' : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (hφ' : IsAutomorphicForm φ')
    (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) {c : ℂ} (hcr : c.re = 0) :
    DifferentiableOn ℂ (fun s => rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf
      (s + c)) (shiftDom c \ {1}) ∧
    Tendsto (fun s => (s - 1) * rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf
      (s + c)) (𝓝[≠] 1) (𝓝 (if c = 0 then (∫ v, Φ v) * finMass Φf 1 / n *
        ∫ g, φ g * starRingEnd ℂ (φ' g) ∂rsMeasure n else 0)) := by
  obtain ⟨-, hd, hres⟩ := rs_global hVW hn hφ hc hφ'.toSmoothAuto Φ Φf
  exact shift_continuation hd hres hcr

end Selberg.Automorphic.RS
