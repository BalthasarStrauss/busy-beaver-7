(* BSIM7_679.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453712919 ops=23029703 p=12 *)
Lemma bsim_679_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RB1LD_1RF1LA_1RG1RC_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=105129338710809 ops=23187186 p=12 *)
Lemma bsim_679_01 : halts (TM_from_str "1RB0LA_0RC1RF_1LC1RD_0RE1LA_1RA0RB_1LC0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23187202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36602029333 ops=23227628 p=12 *)
Lemma bsim_679_02 : halts (TM_from_str "1RB1RC_0LA0RD_1LD1RG_0LF1RE_---1LF_1RA0LC_0RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
