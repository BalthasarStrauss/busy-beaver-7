(* BSIM7_229.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082602340033 ops=34687659 p=12 *)
Lemma bsim_229_00 : halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1LE1LG_0RB0LF_1RB0RF_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34687675). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84815775181 ops=40359921 p=12 *)
Lemma bsim_229_01 : halts (TM_from_str "1RB0LC_0LC0RF_1RE1LD_0LC1LC_0RA0RB_1LB1RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40359937). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71318948817014 ops=43060429 p=7 *)
Lemma bsim_229_02 : halts (TM_from_str "1RB---_0LC1LB_0LG0LD_1LE1LB_1RE1LF_1LA0RF_0LE1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 43060445). vm_cast_no_check (eq_refl (Some true)). Qed.
