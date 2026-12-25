(* BSIM7_299.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773899769155 ops=29471573 p=12 *)
Lemma bsim_299_00 : halts (TM_from_str "1RB---_0RC0RA_1RD1LE_1LE0RG_1RF0LE_0LC0RC_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21337108142782 ops=30950384 p=12 *)
Lemma bsim_299_01 : halts (TM_from_str "1RB1RG_1RC0RF_1LD1LA_1RB1LE_0LC0LE_1RA0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30950400). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18833031544467 ops=31692282 p=12 *)
Lemma bsim_299_02 : halts (TM_from_str "1RB0RF_1LC0RA_1LF1LD_0LE---_0RB0RD_0LG0LB_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31692298). vm_cast_no_check (eq_refl (Some true)). Qed.
