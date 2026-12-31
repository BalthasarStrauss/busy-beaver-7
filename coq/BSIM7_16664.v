(* BSIM7_16664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141514552376117 ops=22749720 p=10 *)
Lemma bsim_16664_00 : halts (TM_from_str "1RB0LG_0RC---_0RD1RC_1RE1LE_1LF1RA_0LA0LF_0RB1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22749736). vm_cast_no_check (eq_refl (Some true)). Qed.
