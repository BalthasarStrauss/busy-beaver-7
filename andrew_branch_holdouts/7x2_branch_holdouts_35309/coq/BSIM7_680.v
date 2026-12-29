(* BSIM7_680.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996254 ops=1507563 p=12 *)
Lemma bsim_680_00 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996277 ops=1507563 p=12 *)
Lemma bsim_680_01 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996258 ops=1507563 p=12 *)
Lemma bsim_680_02 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
