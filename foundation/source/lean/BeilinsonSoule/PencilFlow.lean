module

public import BeilinsonSoule.PencilTable
public import BeilinsonSoule.WebJets
public import Mathlib.Tactic.Linarith

/-!
Verification of the potential on the signed table. We compare base-65536
coefficients of two nonnegative polynomials. Each coefficient is bounded
before the passage from a single equality of integers to Kirchhoff's law.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Pencil

open Finset

def number (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * B ^ i

theorem nextDigit (B n : ℕ) (f : ℕ → ℕ) :
    number B (n+1) f = f 0 + B * number B n (fun i => f (i+1)) := by
  unfold number
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem digits {B n : ℕ} (hB : 0 < B) (f g : ℕ → ℕ)
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B) (h : number B n f = number B n g) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [nextDigit,nextDigit] at h
    have d := congrArg (fun m => m % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
      Nat.mod_eq_of_lt (hg 0)] at d
    rw [d] at h
    have tail := Nat.mul_left_cancel hB (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact d
    | succ i =>
      exact ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i => hf _) (fun i => hg _)
        tail i (Nat.lt_of_succ_lt_succ hi)

def side (s t : ℕ → ℕ) (o v : ℕ) :=
  (∑ i ∈ range 450, ((if v = s i then credit i else 0) +
                       (if v = t i then debit i else 0))) + if v = o then 240 else 0

theorem smallDigit (s t : ℕ → ℕ) (o v : ℕ) : side s t o v < 65536 := by
  have bound (z : ℕ) : potential z < 64 := Nat.mod_lt _ (by decide)
  have h : (∑ i ∈ range 450, ((if v = s i then credit i else 0) +
      (if v = t i then debit i else 0))) ≤ ∑ _i ∈ range 450, (126 : ℕ) := by
    apply sum_le_sum
    intro i _
    have hs := bound (src i)
    have ht := bound (dst i)
    unfold credit debit
    split <;> split <;> omega
  rw [sum_const,card_range,smul_eq_mul] at h
  have extra : (if v = o then 240 else 0 : ℕ) ≤ 240 := by split <;> decide
  unfold side
  omega

private theorem atPoint {R : Type*} [CommSemiring R] (w : ℕ → R) (u k : ℕ) (hu : u < 192) :
    (∑ v ∈ range 192, ((if v = u then k else 0 : ℕ) : R) * w v) = (k : R) * w u := by
  rw [sum_eq_single_of_mem u (mem_range.mpr hu)]
  · simp
  · intro j _ hj
    simp [hj]

theorem evaluate {R : Type*} [CommSemiring R] (w : ℕ → R) (s t : ℕ → ℕ) (o : ℕ)
    (hs : ∀ i : Row, s i.val < 192) (ht : ∀ i : Row, t i.val < 192) (ho : o < 192) :
    (∑ v ∈ range 192, (side s t o v : R)*w v) =
    (∑ i ∈ range 450, ((credit i : R)*w (s i) + (debit i : R)*w (t i))) + 240*w o := by
  unfold side
  simp only [Nat.cast_add,Nat.cast_sum,add_mul,sum_mul]
  rw [sum_add_distrib, sum_comm, atPoint w o 240 ho, Nat.cast_ofNat]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  let k : Row := ⟨i,mem_range.mp hi⟩
  rw [sum_add_distrib,atPoint w (s i) _ (hs k),atPoint w (t i) _ (ht k)]

theorem accum (w : ℕ → ℕ) (n : ℕ) : (∑ i ∈ range n, w i) = accumulate w n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [sum_range_succ, ih, accumulate]

set_option maxRecDepth 4096 in
theorem balanced : ∀ i < 192, side src dst 0 i = side dst src 31 i := by
  refine digits (B := 65536) (by decide) _ _ (smallDigit _ _ _) (smallDigit _ _ _) ?_
  have h₁ (i : Row) := (levels i).1
  have h₂ (i : Row) := (levels i).2.1
  let w (v : ℕ) := 65536^v
  have l := evaluate w _ _ 0 h₁ h₂ (by decide)
  have r := evaluate w _ _ 31 h₂ h₁ (by decide)
  simp only [Nat.cast_id] at l r
  change number 65536 192 (side src dst 0) = (∑ i ∈ range 450, inflow i) + 240 * 1 at l
  change number 65536 192 (side dst src 31) = (∑ i ∈ range 450, outflow i) + 240 * 65536^31 at r
  rw [l,r,accum,accum,mul_one]
  exact packedBalance

def gradient (w : ℕ → ℚ) (i : ℕ) := w (src i) - w (dst i)
def voltage (v : ℕ) : ℚ := potential v
def flow (i : ℕ) : ℚ := gradient voltage i / 240
def Reads (z : ℕ → ℚ) := ∀ w : ℕ → ℚ,
    (∑ i ∈ range 450, z i * gradient w i) = w 31 - w 0

theorem signedFlow (i : ℕ) :
    (credit i : ℚ) - (debit i : ℚ) = gradient voltage i := by
  unfold credit debit gradient voltage
  rcases le_total (potential (src i)) (potential (dst i)) with h | h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring

theorem reads : Reads flow := by
  intro w
  have h : (∑ v ∈ range 192, (side src dst 0 v : ℚ)*w v) =
      ∑ v ∈ range 192, (side dst src 31 v : ℚ)*w v := by
    refine sum_congr rfl ?_
    intro v hv
    rw [balanced v (mem_range.mp hv)]
  have h₁ (i : Row) := (levels i).1
  have h₂ (i : Row) := (levels i).2.1
  rw [evaluate w _ _ 0 h₁ h₂ (by decide),evaluate w _ _ 31 h₂ h₁ (by decide)] at h
  calc
    _ = (∑ i ∈ range 450, ((credit i : ℚ)*w (src i) + (debit i : ℚ)*w (dst i) -
          ((credit i : ℚ)*w (dst i) + (debit i : ℚ)*w (src i)))) / 240 := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl ?_
      intro i _
      unfold flow
      rw [← signedFlow]
      unfold gradient
      ring
    _ = _ := by rw [sum_sub_distrib]; linarith

end BeilinsonSoule.Pencil
