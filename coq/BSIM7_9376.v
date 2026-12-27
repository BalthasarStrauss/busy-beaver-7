(* BSIM7_9376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103331715886304 ops=42124620 p=12 *)
Lemma bsim_9376_00 : halts (TM_from_str "1RB0RB_1RC1LE_1LD0RC_0LF1LB_1LD---_0RB1LG_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42124636). vm_cast_no_check (eq_refl (Some true)). Qed.
