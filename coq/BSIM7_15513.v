(* BSIM7_15513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66633727839 ops=26636710 p=7 *)
Lemma bsim_15513_00 : halts (TM_from_str "1RB0RB_1RC0LE_0RD1RG_1LA---_1LG1LF_1RA1LF_1RA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26636726). vm_cast_no_check (eq_refl (Some true)). Qed.
