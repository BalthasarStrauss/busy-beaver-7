(* BSIM7_6664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5922455004732 ops=21715774 p=10 *)
Lemma bsim_6664_00 : halts (TM_from_str "1RB0RB_1RC0LF_0RD1RG_1RE1RC_1LB0RA_1LA1LB_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21715790). vm_cast_no_check (eq_refl (Some true)). Qed.
