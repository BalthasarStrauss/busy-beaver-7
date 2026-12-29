(* BSIM7_11640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965067925557 ops=43890277 p=12 *)
Lemma bsim_11640_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0RF---_1LG0LF_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
