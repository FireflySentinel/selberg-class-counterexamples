module

public import SelbergOrthogonality.Automorphic.RS.KirAssemble

@[expose] public section

namespace Selberg.Automorphic.RS

theorem d3e (m : ℕ) : D3e m := fun _ _ _ _ hK _ hψ _ hα hαc hαs =>
  ⟨isSmoothAuto_gardF hK hα hαc hαs hψ, isCuspForm_gardF hK hα hαc hψ,
    admissible_gardF hK hα hαc hαs hψ⟩

end Selberg.Automorphic.RS
