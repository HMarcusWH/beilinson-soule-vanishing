import RankSigns

/-!
Equivariant averaging of vertical primitives, with explicit permutation control.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {M U : Type} [AddCommGroup M] [Module ℚ M]

def signMean : ℕ → (List V → M) → List V → M
  | 0,h,L => if L = [] then h [] else 0
  | p+1,h,L => ((p+1:ℕ):ℚ)⁻¹ • collect (fun a => signMean p (fun K => h (a::K))) L

theorem signed_mean (p : ℕ) (h : List V → M) : Signed (signMean p h) := by
  induction p generalizing h with
  | zero =>
    intro I x y L
    simp [signMean]
  | succ p ih =>
    intro I x y L
    let u : V → List V → M := fun a => signMean p (fun K => h (a::K))
    have hh : Signed (collect u) := signed_collect fun _ => ih _
    rw [signMean,signMean,hh I x y L,smul_neg]

theorem signMean_value (p : ℕ) {f h : List V → M} {L : List V}
    (hl : L.length = p) (hh : Signed h) (he : ∀ K, K.Perm L → f K = h K) :
    signMean p f L = h L := by
  induction p generalizing f h L with
  | zero =>
    have := List.length_eq_zero_iff.mp hl
    subst L
    rw [signMean,ite_eq_left rfl,he _ (List.Perm.refl _)]
  | succ p ih =>
    have ha : collect (fun a => signMean p (fun K => f (a::K))) L =
        collect (fun a K => h (a::K)) L := by
      refine collect_congr fun a K hK => ?_
      have hk := hK.length_eq.trans hl
      exact ih (Nat.succ.inj hk) (signed_cons hh a)
        (fun J hj => he _ ((hj.cons a).trans hK))
    rw [signMean,ha,collect_signed hh,hl,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity)]

variable {B : Design G V} {h g : Row G V} {L : List V}

omit [Group G] in
theorem mean_at (p : ℕ) (h : Row G V) (x : Chain G) (L : List V) :
    signMean p h L x = signMean p (fun K => h K x) L := by
  induction p generalizing h L with
  | zero =>
    rw [signMean,signMean]
    split <;> rfl
  | succ p ih =>
    rw [signMean,signMean,LinearMap.smul_apply]
    congr 1
    refine (collect_map (atChain x) _ _).trans (collect_congr ?_)
    exact fun a K _ => ih _ _

theorem mean_list (f : U → V) (p : ℕ) (h : List V → M) (L : List U) :
    signMean p h (L.map f) = signMean p (fun K => h (K.map f)) L := by
  induction p generalizing h L with
  | zero => simp [signMean]
  | succ p ih =>
    rw [signMean,signMean,collect_list]
    congr 1
    refine collect_congr fun a K _ => ?_
    exact ih _ _

theorem mean_natural (p : ℕ) (hn : Natural B g) : Natural B (signMean p g) := by
  intro a L x
  rw [mean_at,mean_at,move,mean_list]
  exact congrArg (fun h => signMean p h L) (funext fun K => hn a K x)

def Ordered (B : Design G V) :=
  ∀ {K L : List V}, K.Perm L → B.good L → B.good K

theorem mean_integrates (ho : Ordered B) (hs : Signed h) (he : Integrates B p q h g) :
    Integrates B p q h (signMean p g) := by
  intro K hK x hx
  rw [mean_at]
  refine signMean_value p (h := fun L => h L x) hK.2 ?_ ?_
  · intro I a b L
    exact congrArg (fun l : Form G => l x) (hs I a b L)
  · exact fun L hL => he L ⟨ho hL hK.1,hL.length_eq.trans hK.2⟩ x hx

theorem signed_skew (B : Design G V) (hs : Signed h) : Skew B p h := by
  intro K hK hp
  have he := hK.2
  match K with
  | [] | [_] => simp at he;omega
  | a::b::t => exact hs [] a b t

#print axioms signed_mean
#print axioms signMean_value
#print axioms mean_at
#print axioms mean_list
#print axioms mean_natural
#print axioms mean_integrates
#print axioms signed_skew

end WeightProof.Frame
