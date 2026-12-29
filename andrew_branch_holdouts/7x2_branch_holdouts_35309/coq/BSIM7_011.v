(* BSIM7_011.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12791120888 ops=276142 p=12 *)
Lemma bsim_011_00 : halts (TM_from_str "1RB0RE_1LC1LA_---1LD_1RA0LD_0RG1RF_1RB1RG_1RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 276158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12067513141 ops=278387 p=12 *)
Lemma bsim_011_01 : halts (TM_from_str "1RB0RC_1RC0RG_1RD0LC_1LE1RF_---1LC_0RA0LD_0RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 278403). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675617560 ops=279311 p=12 *)
Lemma bsim_011_02 : halts (TM_from_str "1RB---_0RC1RF_0RD1RC_1LD1LE_1RB0LE_1RG1RB_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.
