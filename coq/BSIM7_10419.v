(* BSIM7_10419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40428107896972 ops=44492414 p=12 *)
Lemma bsim_10419_00 : halts (TM_from_str "1RB0RB_1LC0RD_1RG1LD_1RE0LF_1LF1RC_1RD1LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44492430). vm_cast_no_check (eq_refl (Some true)). Qed.
