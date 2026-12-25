(* BSIM7_451.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53829305816 ops=30231587 p=12 *)
Lemma bsim_451_00 : halts (TM_from_str "1RB1RD_1LC0RF_0RA1LB_1LE1RA_---0LD_0RG0LC_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30231603). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=99533894927 ops=30526682 p=12 *)
Lemma bsim_451_01 : halts (TM_from_str "1RB1LD_1RC1RB_1LA1RF_1LC0RE_0LF0LC_1LG0RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30526698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38310931904203 ops=31533817 p=12 *)
Lemma bsim_451_02 : halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE1RG_1RF1LC_---0RA_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31533833). vm_cast_no_check (eq_refl (Some true)). Qed.
