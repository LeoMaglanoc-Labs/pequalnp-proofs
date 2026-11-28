import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1048 : (let header := fun z : Nat => List.replicate z true ++ [false]
let pairs := fun n : Nat => (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
let bits := fun (width value : Nat) => (List.range width).map (fun h => value.testBit h)
∃ (M : Turing.TM2ComputableAux Bool Bool) (c : Nat), (∀ i, Finite (M.tm.Γ i)) ∧
∀ (k w : Nat) (E P H : Finset (Fin k × Fin k)) (rows : List (Finset (Fin k × Fin k) × Bool)),
  (∀ e ∈ E, e.1 < e.2) → (∀ e ∈ P, e.1 < e.2) → (∀ e ∈ H, e.1 < e.2) →
  let ends := fun e : Fin k × Fin k => ({e.1,e.2} : Finset (Fin k))
  let valid := fun Q : Finset (Fin k × Fin k) => Q ⊆ E ∧
    ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → Disjoint (ends e) (ends f)
  let signed := fun Q : Finset (Fin k × Fin k) =>
    ((rows.filter (fun t => t.2 && decide (Q ⊆ t.1))).length : Int) -
      ((rows.filter (fun t => !t.2 && decide (Q ⊆ t.1))).length : Int)
  let together := fun e f => ∃ Q, valid Q ∧ e ∈ Q ∧ f ∈ Q ∧ signed Q ≠ 0
  let tag := fun e : Fin k × Fin k => k+e.1.val*k+e.2.val
  let vertices := (Finset.range k) ∪ E.image tag
  let layout := List.range k ++ (pairs k).map tag
  let decomp := fun (width t : Nat) (par : Fin (t+1) → Fin (t+1))
      (B : Fin (t+1) → Finset Nat) =>
    par 0 = 0 ∧ (∀ i, i ≠ 0 → par i < i) ∧
    (∀ i, B i ⊆ vertices ∧ (B i).card ≤ width+1) ∧
    (∀ v ∈ vertices, ∃ a, v ∈ B a ∧ ∀ i, v ∈ B i → i ≠ a → i ≠ 0 ∧ v ∈ B (par i)) ∧
    (∀ e ∈ E, (∃ i, tag e ∈ B i ∧ e.1.val ∈ B i) ∧ (∃ i, tag e ∈ B i ∧ e.2.val ∈ B i)) ∧
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → together e f → ∃ i, tag e ∈ B i ∧ tag f ∈ B i
  let treeword := fun (t : Nat) (par : Fin (t+1) → Fin (t+1)) (B : Fin (t+1) → Finset Nat) =>
    header (t+1) ++ (List.finRange (t+1)).flatMap (fun i =>
      bits ((t+1).log2+1) (par i).val ++ layout.map (fun v => decide (v ∈ B i)))
  ∀ (t : Nat) (par : Fin (t+1) → Fin (t+1)) (B : Fin (t+1) → Finset Nat), decomp w t par B →
  let mask := fun A : Finset (Fin k × Fin k) => (pairs k).map (fun e => decide (e ∈ A))
  let x := header k ++ header w ++ mask E ++ mask P ++ mask H ++ header rows.length ++
    rows.flatMap (fun r => r.2 :: mask r.1) ++ treeword t par B
  let score := fun Q : Finset (Fin k × Fin k) => (rows.filter
    (fun r => decide (decide ((Q ∩ r.1).Nonempty) = r.2))).length
  let count := fun s j : Nat => (E.powerset.filter (fun Q =>
    valid Q ∧ P ⊆ Q ∧ Disjoint Q H ∧ Q.card = s ∧ score Q = j)).card
  let out := (List.range (k/2+1)).flatMap (fun s => (List.range (rows.length+1)).flatMap
    (fun j => bits ((pairs k).length+1) (count s j)))
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (out.map M.outputAlphabet.invFun)) (2^(c*(w+1))*(x.length+2)^c))) := by
  sorry
