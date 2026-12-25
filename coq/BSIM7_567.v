(* BSIM7_567.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724205532 ops=48018730 p=12 *)
Lemma bsim_567_00 : halts (TM_from_str "1RB1LF_1RC0RG_1LD1RC_1LA1LE_1LD1RF_0LD0RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=167334827567 ops=48018839 p=12 *)
Lemma bsim_567_01 : halts (TM_from_str "1RB0LF_1LC1RB_---1LD_1LE1RG_1LF0RA_1RB1LG_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125529511563 ops=48018839 p=12 *)
Lemma bsim_567_02 : halts (TM_from_str "1RB1LF_1LC1RB_---1LD_1LE1RF_1LA0RG_0LC0RD_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.
