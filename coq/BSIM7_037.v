(* BSIM7_037.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 37) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119881313427 ops=38737649 p=12 *)
Lemma bsim_037_00 : halts (TM_from_str "1RB1LF_1LC1LB_1RD1RC_1RE0RE_1LA1RD_1LG0LA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38737665). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138547379644469 ops=38870207 p=11 *)
Lemma bsim_037_01 : halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RA0RE_1RG0RF_---1RA_0RC1LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 38870223). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=100071464094 ops=39056510 p=10 *)
Lemma bsim_037_02 : halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1LB_1LC0RC_1LG---_0LA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39056526). vm_cast_no_check (eq_refl (Some true)). Qed.
