(* BSIM7_208.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10819938268 ops=487072 p=8 *)
Lemma bsim_208_00 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1RD0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18675824919 ops=489112 p=9 *)
Lemma bsim_208_01 : halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA1LG_0LB1LC_1RD0RF_1LB1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 489128). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387771092 ops=490561 p=12 *)
Lemma bsim_208_02 : halts (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LE0LG_1RG0LF_1LE0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.
