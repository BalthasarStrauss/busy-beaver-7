(* BSIM7_001.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153909242325 ops=1486253 p=12 *)
Lemma bsim_001_00 : halts (TM_from_str "1RB1RG_1RC1LD_1LD0RA_1RE0LD_0RF---_0LC0LG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123101652 ops=1507560 p=12 *)
Lemma bsim_001_01 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RG---_0LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461034 ops=1507560 p=12 *)
Lemma bsim_001_02 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RG---_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
