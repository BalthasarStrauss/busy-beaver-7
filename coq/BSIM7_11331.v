(* BSIM7_11331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199822139632865 ops=46864089 p=12 *)
Lemma bsim_11331_00 : halts (TM_from_str "1RB0RD_1LC0RB_1RA1LB_1RB0LE_0LF---_1LG1LF_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46864105). vm_cast_no_check (eq_refl (Some true)). Qed.
