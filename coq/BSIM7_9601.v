(* BSIM7_9601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2613731647416 ops=23335783 p=12 *)
Lemma bsim_9601_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_1LE0RB_1LG0LF_0LD---_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23335799). vm_cast_no_check (eq_refl (Some true)). Qed.
