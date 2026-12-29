(* BSIM7_211.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15484624980 ops=490561 p=12 *)
Lemma bsim_211_00 : halts (TM_from_str "1RB0RF_0RC0RA_1RD0LA_1LE0LF_1RF0LE_0LG1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387821900 ops=490561 p=12 *)
Lemma bsim_211_01 : halts (TM_from_str "1RB0RF_0RC0RA_1RD0LA_1LE1RB_0LF0LE_1RG1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387974296 ops=490561 p=12 *)
Lemma bsim_211_02 : halts (TM_from_str "1RB0RF_0RC0RA_1RD0LA_1LE1RB_1RF0LE_0LG1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.
