(* BSIM7_8977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106439643794 ops=41283665 p=12 *)
Lemma bsim_8977_00 : halts (TM_from_str "1RB1RC_0RC0RB_1LD0RF_1LE0LE_1LF1RB_0LA1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41283681). vm_cast_no_check (eq_refl (Some true)). Qed.
