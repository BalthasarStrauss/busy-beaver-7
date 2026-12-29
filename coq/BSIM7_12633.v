(* BSIM7_12633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=265823792954054 ops=22282286 p=12 *)
Lemma bsim_12633_00 : halts (TM_from_str "1RB1RC_0LC1RA_1RG0RD_1RE---_1LF0LC_0LB0LE_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282302). vm_cast_no_check (eq_refl (Some true)). Qed.
