(* BSIM7_349.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38136338109 ops=675101 p=12 *)
Lemma bsim_349_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD0RG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38136338105 ops=675101 p=12 *)
Lemma bsim_349_01 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11099049941 ops=675317 p=7 *)
Lemma bsim_349_02 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_---1LB_0RC0RF_0RA1RG_0LA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 675333). vm_cast_no_check (eq_refl (Some true)). Qed.
