(* BSIM7_15718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66221214635 ops=27208407 p=12 *)
Lemma bsim_15718_00 : halts (TM_from_str "1RB0LE_1LC1LF_0RD1LC_---1RA_1LF1LA_1RG1RD_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27208423). vm_cast_no_check (eq_refl (Some true)). Qed.
