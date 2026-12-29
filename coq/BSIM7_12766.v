(* BSIM7_12766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10799383062519 ops=20188939 p=12 *)
Lemma bsim_12766_00 : halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1LE0RE_1RG0LF_0LE1LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20188955). vm_cast_no_check (eq_refl (Some true)). Qed.
