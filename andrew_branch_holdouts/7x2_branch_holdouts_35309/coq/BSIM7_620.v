(* BSIM7_620.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996222 ops=1507560 p=12 *)
Lemma bsim_620_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996224 ops=1507560 p=12 *)
Lemma bsim_620_01 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996228 ops=1507560 p=12 *)
Lemma bsim_620_02 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
