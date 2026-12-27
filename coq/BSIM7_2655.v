(* BSIM7_2655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26448779110 ops=34733839 p=8 *)
Lemma bsim_2655_00 : halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0LE1LE_0LB0LE_---1LG_1LB0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34733855). vm_cast_no_check (eq_refl (Some true)). Qed.
