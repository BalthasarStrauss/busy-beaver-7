(* BSIM7_16317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27865610884880 ops=21298395 p=12 *)
Lemma bsim_16317_00 : halts (TM_from_str "1RB1LB_1LC0LB_0RD0LB_1RF0LE_1RC---_0RA0RG_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21298411). vm_cast_no_check (eq_refl (Some true)). Qed.
