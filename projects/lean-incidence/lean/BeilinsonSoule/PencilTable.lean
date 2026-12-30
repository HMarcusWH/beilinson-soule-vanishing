module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Basic

/-!
The 450 normalized signed rows as differences of coordinates. The order and
signs are those of pencil_network.py. Each row uses two bytes, source first.
Bits are read from the least significant end of each integer. Vertex 31 is
the top coefficient and vertex 0 is the coefficient of the prescribed source.
-/

@[expose] public section

namespace BeilinsonSoule.Pencil

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def endpoint : Nat := 0x8f16b01c3400003434000034821328580028168e1692003700282800002845078f389e1944071aa3169292161692452aac1c0b59432c00734a006266168e8e16168e640db06767374a6767617f716aad1aa4b01c1cb0b01c5b0b692c2c35922c690e7000199f630d298013839f19199f9f195b825a454526834565acbbadada491ad3500710000381fbe620da019a62d1cacac1c1cacbc1f0e6819a10e678c151382821313825a0b199d27001381570b004c48000b57570b0b57af1cbd1f89155a0b0b5a5a0b0048480000481690169090161690137fbe1f1fbebe1f168f8f16168f660e891515898915a31a1aa3a31a9d19199d9d198f89728f8faf0d64640d0d64074545070745158b1cad003535000035580b2c007200002d1fbdbd1f1fbd0d63630d0d630071710000717f13137f7f1329000b58580b0b58a51a0d65ae738c15158c8c151cae16910049bb6a91bbbba46a91a46a91a400292900002949000049490007460038380000382e7171a59071610d002c2c00002ca61aa51a1aa5a51a1cafaf1c1caf002a0d62620d0d62660e0e66660e002d2d00002da21a26005bbd9e5b5ba24c00004c4c008d150746460707467300007373000d61610d0d616a0e0072720000726646596666bfa01919a0a0192e7f7fa5907fa52e2e9090a55863485858a1bda2a2829ea282bdbd9e9e82a41a1aa4a41a83131383831307439116169191160b59590b0b5944070744440780132e00bf1f003737000037702929a08b2927348a1562bf46626259bf4659bf4659690e0e69690ebb1f002e2e00002e9daeae4ca3ae158b8b15158b7080808ba0808b7070a0a08b0d65650d0d65700000707000bc1f1fbcbc1fbb1f1fbbbb1f074343070743a66849a6a6571aa6a61a1aa6bf1f1fbfbf1f8ebe8e81478e8e8a5a83265a5a2a83262a83262a6849492d57492d686857572d659f8c6565bc694343359243356969929235b061614a37614ab0b037374abe4747818a4781bebe8a8a81a3739da3a34c739d4c739d4c1380801313800e67670e0e670e6a6a0e0e6a2700002727008d15158d8d152a00002a2a00643434448d3438898972af89723838afaf72ae1c1caeae1c680e0e68680e1cadad1c1cad470744648d444427648d27648d27a21a1aa2a21a004a4a00004a158a8a15158a19a1a11919a15b0b0b5b5b0b199e9e19199e9fbcbcac8cbcac9f9f8c8cac48a163484828a16328a16328002626000026138181131381074747070747

def walks : Nat := 0x461a7ce8552d80e77afaf1527f238a282fa569fa0d9452bddb67d9c9a10c002edf40c756180cb5562309c861e2cd560b92d5e84f954881c2ca1878d8e599b94dbd9734d98283615654cde97a400919d3211189c492355d9be3ba6c7c248e739528f890a235665fcb5dc268c10e7498498da91bd45a8afe348b7315e94c68ca29cb221a0bb0689

def backwards : Nat := 0x6a02746d0cd8f1129fe3495228c5f2

def owner : Nat := 0x48000000006000000000001800006050000010100300000000000a004c0000000001e00200021c0000000500000000000160580009000000000039ac00040000c000400280400022004c00001e00000a4a0000000a0014000000000003000018820000000000b000000000004180000000000004400800080016000000000132840001c003080080000000000000002000524000040070000100120000004c00200000022004e40002030000000000000000000001c00018a41040003c00000089460c00000901c00000b0000001c0f0000001c00201e0039a0080050000000003000608b400680000000030000000000000000000000116800801c60034004800b00125218000000002413938007000f

def levelData : Nat := 0x2492000000049120001228a44a00000001148a28a0000894800000000b6d0000a48948a000051480000000516d4a4800000005a2d00016d16db400000030d80d86000d8600600006

def potentialData : Nat := 0x6186186249249249249249071c730c9249249071cc1cc1c730c1e49249249249249073071cc1cc1cc1e49249241cc3071e49249249249249240c30c392492490c1c71cc3071cc1e49249243073071e49249249249249039030c330c1c71e49249249249249030e40c39249249030c39030c30c3924924924924909909264909264264924909264264924264924924900

abbrev Row := Fin 450
abbrev Route := Fin 20

def src (e : ℕ) := (endpoint >>> (16*e)) % 256
def dst (e : ℕ) := (endpoint >>> (16*e+8)) % 256
def depth (v : ℕ) := (levelData >>> (3*v)) % 8
def potential (v : ℕ) := (potentialData >>> (6*v)) % 64
def edge (a j : ℕ) := (walks >>> (9*(6*a+j))) % 512
def rev (a j : ℕ) := (backwards >>> (6*a+j)) % 2
def label (e : ℕ) := (owner >>> (5*e)) % 32
def start (a j : ℕ) :=
  if rev a j = 0 then src (edge a j) else dst (edge a j)
def stop (a j : ℕ) :=
  if rev a j = 0 then dst (edge a j) else src (edge a j)
def lo (e : ℕ) := min (depth (src e)) (depth (dst e))
def hi (e : ℕ) := max (depth (src e)) (depth (dst e))

private theorem rect {n k : ℕ} (p : ℕ → Prop) (hk : k ≠ 0)
    (h : ∀ a : Fin (n / k + 1), ∀ b : Fin k, k*a.val + b.val < n →
      p (k*a.val + b.val)) (i : Fin n) : p i.val := by
  let a : Fin (n / k + 1) := ⟨i.val / k, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.isLt))⟩
  let b : Fin k := ⟨i.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩
  have he : k*a.val + b.val = i.val := Nat.div_add_mod i.val k
  have hh := h a b (he.symm ▸ i.isLt)
  rwa [he] at hh

theorem levels : ∀ i : Row,
    src i.val < 192 ∧ dst i.val < 192 ∧ hi i.val ≤ lo i.val + 1 ∧ hi i.val ≤ 6 :=
  rect (k := 25) (n := 450) (fun u =>
    src u < 192 ∧ dst u < 192 ∧ hi u ≤ lo u + 1 ∧ hi u ≤ 6)
    (by decide) (by decide +kernel)

theorem terminals : depth 31 = 0 ∧ depth 0 = 6 ∧ potential 31 = 36 ∧ potential 0 = 0 := by
  decide +kernel

theorem packed : ∀ a : Route, ∀ j : Fin 6, edge a.val j.val < 450 ∧
    label (edge a.val j.val) = a.val := by
  decide +kernel

theorem endpoints : ∀ a : Route, start a.val 0 = 31 ∧ stop a.val 5 = 0 ∧
    ∀ j : Fin 5, stop a.val j.val = start a.val (j.val+1) := by
  decide +kernel

theorem top : ∀ i : Row, src i.val = 31 ∨ dst i.val = 31 →
    label i.val < 20 ∧ edge (label i.val) 0 = i.val :=
  rect (k := 25) (n := 450) (fun u => src u = 31 ∨ dst u = 31 →
    label u < 20 ∧ edge (label u) 0 = u)
    (by decide) (by decide +kernel)

def credit (i : ℕ) := potential (src i) - potential (dst i)
def debit (i : ℕ) := potential (dst i) - potential (src i)

def inflow (i : ℕ) := credit i * 65536 ^ src i + debit i * 65536 ^ dst i
def outflow (i : ℕ) := credit i * 65536 ^ dst i + debit i * 65536 ^ src i

def accumulate (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulate w i + w i

theorem packedBalance :
    accumulate inflow 450 + 240 = accumulate outflow 450 + 240 * 65536 ^ 31 := by
  decide +kernel

end BeilinsonSoule.Pencil
