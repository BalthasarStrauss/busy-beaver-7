(* BSIM7_627.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210503150686 ops=72406495 p=12 *)
Lemma bsim_627_00 : halts (TM_from_str "1RB1LE_1RC0LG_1RD1RB_0LA0RC_0RF1LA_---0RE_1LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72406511). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=210503139599 ops=72406495 p=12 *)
Lemma bsim_627_01 : halts (TM_from_str "1RB1RF_0LC1LF_1RD1LD_0RE1LC_1RG1RF_1RA0LB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72406511). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=210539466601 ops=72407448 p=12 *)
Lemma bsim_627_02 : halts (TM_from_str "1RB0LB_0LC1RA_1RB1LD_1LC0RE_1RF1RD_1LG1RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72407464). vm_cast_no_check (eq_refl (Some true)). Qed.
