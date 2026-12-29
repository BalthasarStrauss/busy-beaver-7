(* BSIM7_12295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52617266991 ops=25633862 p=12 *)
Lemma bsim_12295_00 : halts (TM_from_str "1RB1RC_1LA---_0RD1LC_0LB0LE_1RF1LD_1RG0RC_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
