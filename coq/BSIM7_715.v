(* BSIM7_715.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255723809702 ops=36194391 p=10 *)
Lemma bsim_715_00 : halts (TM_from_str "1RB0LD_1LC1RD_1LF1LA_0RC1RE_0LC---_1RG0LC_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36194407). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270885834728 ops=36310038 p=12 *)
Lemma bsim_715_01 : halts (TM_from_str "1RB0LC_0LA0RF_1RD1LB_0LE0RC_1RA1RE_1LG1RF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36310054). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140737555466410 ops=36314605 p=10 *)
Lemma bsim_715_02 : halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LF1RE_0RC---_1LA0LF_0RD0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36314621). vm_cast_no_check (eq_refl (Some true)). Qed.
