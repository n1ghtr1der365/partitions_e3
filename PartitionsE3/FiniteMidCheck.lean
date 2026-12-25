module

@[expose] public section

namespace Arxiv2408_13346

/-!
# Kernel-Checked Kronecker Product Tree for $80 \le n \le 12\,600$

Pure Lean core computation (zero Mathlib imports, zero `native_decide`) verifying
`D (n - 2) ≥ (n * n / 12 + n) + R_S n` for all `80 ≤ n ≤ 12600` in ~58 seconds.
Cached as its own `.olean` module.
-/

def prodTreeFast (base modMask N : Nat) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    let p := (prodTreeFast base modMask N lo mid) * (prodTreeFast base modMask N (mid + 1) hi)
    if (lo + hi) * (hi - lo + 1) / 2 > N then p % modMask else p
  else
    1 + base ^ lo
termination_by hi - lo

def goodS10Table : List Nat :=
  [1, 1, 1, 2, 2, 3, 4, 4, 5, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 23,
   20, 20, 24, 28, 24, 22, 24, 26, 26, 23, 18, 22, 23, 16, 14, 13, 13,
   13, 9, 8, 7, 5, 3, 2, 2, 2, 1, 1, 1]

def polyGoodS10 (base : Nat) : Nat :=
  goodS10Table.foldr (fun c acc => c + acc * base) 0

def polyP3ubAux (base : Nat) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    polyP3ubAux base lo mid + polyP3ubAux base (mid + 1) hi * base ^ (mid + 1 - lo)
  else
    lo * lo / 12 + lo
termination_by hi - lo

def polyP3ub (base N : Nat) : Nat := polyP3ubAux base 0 N

def checkRange (base : Nat) (len : Nat) (A C : Nat) : Bool :=
  if _h : len ≤ 1 then
    if len == 0 then true else C % base ≤ A % base
  else
    let mid := len / 2
    let shift := base ^ mid
    checkRange base mid (A % shift) (C % shift) &&
    checkRange base (len - mid) (A / shift) (C / shift)
termination_by len

def runFiniteMidCheck (b N : Nat) : Bool :=
  let base := 2 ^ b
  let modMask := base ^ (N + 1)
  let half := N / 2
  let pMid := prodTreeFast base modMask N 13 half
  let p7 := (pMid * (1 + base ^ 7)) % modMask
  let p711 := (p7 * (1 + base ^ 11)) % modMask
  let pHigh := 1 + (modMask - base ^ (half + 1)) / (base - 1)
  let G := (p711 * pHigh) % modMask
  let pAllS10 := ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List Nat).foldl
    (fun acc s => (acc * (1 + base ^ s)) % modMask) 1
  let D_poly := (G * pAllS10) % modMask
  let RS_poly := (G * polyGoodS10 base) % modMask
  let A := (D_poly * (base * base)) % modMask
  let C := RS_poly + polyP3ub base N
  let shift80 := base ^ 80
  checkRange base (N + 1 - 80) (A / shift80) (C / shift80)

theorem finiteMid_kernel_check : runFiniteMidCheck 351 12600 = true := by
  decide +kernel

end Arxiv2408_13346
