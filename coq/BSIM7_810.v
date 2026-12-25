(* BSIM7_810.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773946716136 ops=29471585 p=12 *)
Lemma bsim_810_00 : halts (TM_from_str "1RB0LF_1LC0RE_0LD0LC_0RE1RB_0LF1RF_1RG---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88043108404004 ops=29659952 p=12 *)
Lemma bsim_810_01 : halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LD0RE_1RA0LF_1LE1LF_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29659968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33539935350427 ops=29850333 p=12 *)
Lemma bsim_810_02 : halts (TM_from_str "1RB0RE_1RC1RB_0RD0RF_1LE1LD_1LA1LC_1RG0LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.
