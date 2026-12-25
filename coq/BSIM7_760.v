(* BSIM7_760.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96502473188913 ops=37822743 p=12 *)
Lemma bsim_760_00 : halts (TM_from_str "1RB1LE_1RC1RD_0RD1RC_1LA0RF_0LD1LB_1RG0RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822759). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144753661154172 ops=37822746 p=12 *)
Lemma bsim_760_01 : halts (TM_from_str "1RB0RC_1RC0LF_1LD0RF_1LG1RE_---1LF_0RD1RA_1RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822762). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128669936471007 ops=37822746 p=12 *)
Lemma bsim_760_02 : halts (TM_from_str "1RB0RC_1RC0LG_1LD0RF_1LE1RA_1RG0LC_0RG1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822762). vm_cast_no_check (eq_refl (Some true)). Qed.
