(* BSIM7_143.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=820170695261 ops=30643503 p=12 *)
Lemma bsim_143_00 : halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0RE1LG_1RA1RF_1LB1RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30643519). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123331960130902 ops=43901196 p=12 *)
Lemma bsim_143_01 : halts (TM_from_str "1RB0LA_0RC0RG_1RD0RC_0RE1RE_1LF1RG_1LE---_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43901212). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=431996512410307 ops=76319906 p=12 *)
Lemma bsim_143_02 : halts (TM_from_str "1RB0LC_1RC1LF_1LD0RG_1LF0RE_---1RD_1RB0LA_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 76319922). vm_cast_no_check (eq_refl (Some true)). Qed.
