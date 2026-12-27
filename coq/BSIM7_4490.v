(* BSIM7_4490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79028737775863 ops=33462512 p=8 *)
Lemma bsim_4490_00 : halts (TM_from_str "1RB0LF_1RC1RA_0LC0RD_0RE---_1RF1LA_1LG1LB_0LE1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33462528). vm_cast_no_check (eq_refl (Some true)). Qed.
