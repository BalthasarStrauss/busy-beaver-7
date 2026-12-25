(* BSIM7_210.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34940862294 ops=44518586 p=8 *)
Lemma bsim_210_00 : halts (TM_from_str "1RB1RF_1LC---_1LF0RD_0LB0RE_1RC1RE_1LG0LD_0LA1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44518602). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=248837407514 ops=78272880 p=12 *)
Lemma bsim_210_01 : halts (TM_from_str "1RB1RB_1RC0RD_1LD1RF_1RB1LE_0LD0LB_0LA0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78272896). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=405696199388 ops=83506530 p=12 *)
Lemma bsim_210_02 : halts (TM_from_str "1RB1LA_0LC1RE_1LD1LB_1LE1LC_1RF0RG_---0RA_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83506546). vm_cast_no_check (eq_refl (Some true)). Qed.
