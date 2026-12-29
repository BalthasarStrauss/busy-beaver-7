(* BSIM7_12877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27938126442 ops=33831871 p=12 *)
Lemma bsim_12877_00 : halts (TM_from_str "1RB0RB_0LC1LE_1RA1RD_1LB0RA_0LF0RC_1LD0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33831887). vm_cast_no_check (eq_refl (Some true)). Qed.
