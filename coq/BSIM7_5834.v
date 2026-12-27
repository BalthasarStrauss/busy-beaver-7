(* BSIM7_5834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4245533379017 ops=34337336 p=12 *)
Lemma bsim_5834_00 : halts (TM_from_str "1RB1RB_0RC0LE_0RD0LE_1RE1RA_1LF0RG_0LB1LB_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34337352). vm_cast_no_check (eq_refl (Some true)). Qed.
