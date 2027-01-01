import PoleMarginal

/-!
Multiplication by the parameter is represented by one balanced external product.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open WeightProof.Grid WeightProof.Polar WeightProof.Integral Stable

variable {G H L : Type} [Group G] [Group H] [Group L] {p q d m : ℕ}


theorem drops_second (e : p+q=d) (hq : 0 < q) (f : G × H →* L)
    (hf : ∀ a b, f (a,b) = f (a,1)) (x : Hom G p) (y : Hom H q) :
    fwd d f (cross e x y) = 0 := by
  let t := (MonoidHom.id G).prodMap (1 : H →* H)
  have he : f = f.comp t := MonoidHom.ext fun a => hf _ _
  rw [he,← fwd_fwd]
  unfold t
  rw [cross_fwd,fwd_one hq,LinearMap.zero_apply,map_zero,map_zero]

def parameter (F : Type) [Field F] : K (Kt F) 1 :=
  symbol (line (MonoidHom.id (Kt F)ˣ)) (loop (time F))

def suspend (F : Type) [Field F] (hd : 0 < d) : K F d →ₗ[ℚ] K (Kt F) (d+1) :=
  (product (Kt F) (show 1+d=d+1 by omega) (by decide) hd (parameter F)).comp
    (Change.stable (ground F) d)

theorem suspend_symbol (hd : 0 < d) (x : Prim (Single F m) d) :
    suspend F hd (ι m x) =
      symbol (tandem F m) (cross (show 1+d=d+1 by omega) (loop (time F)) x.val) := by
  have he := drops_second (show 1+d=d+1 by omega) hd (reversePart F m)
    (fun _ _ => rfl) (loop (time F)) x.val
  rw [suspend,LinearMap.comp_apply,Change.on_ι]
  change product _ _ _ _ (parameter F) (Integral.value (SquareGL.map (ground F) m) x) = _
  rw [← symbol_primitive hd,parameter,product_symbol,tandem,symbol_join (by omega),
    symbol_apply (reversePart F m),he,map_zero,map_zero,add_zero,bil_symm,bil]
  exact congrArg (fun l => l (cross (show 1+d=d+1 by omega) (loop (time F)) x.val))
    (symbol_perm (twist_perm (MonoidHom.fst _ _)
      ((SquareGL.map (ground F) m).comp (MonoidHom.snd _ _))))

theorem suspend_ordinary [Infinite F] [NeZero m] (hd : 0 < d) (x : Prim (Single F m) d) :
    includePrim (Kt F) (d+1) (suspend F hd (ι m x)) =
      put (m+m) (fwd (d+1) (tandem F m)
        (cross (show 1+d=d+1 by omega) (loop (time F)) x.val)) := by
  rw [suspend_symbol,symbol_apply]
  let z : Prim (Single (Kt F) (m+m)) (d+1) := ⟨_,tandem_primitive x⟩
  change includePrim _ _ (project _ _ (put (m+m) z.val)) = put (m+m) z.val
  rw [← prim_apply,project_primitive (by omega)]

#print axioms drops_second
#print axioms suspend_symbol
#print axioms suspend_ordinary

end WeightProof.Pole
