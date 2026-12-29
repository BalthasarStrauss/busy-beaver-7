(* BSIM7_395.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94174182966 ops=721973 p=12 *)
Lemma bsim_395_00 : halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE1RB_---1LF_1RA0LC_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 721989). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20581385844 ops=722902 p=12 *)
Lemma bsim_395_01 : halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_1RA1LC_0RB0LF_0LC0LA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 722918). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20581385843 ops=722902 p=12 *)
Lemma bsim_395_02 : halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_1RA1LC_0RB0LF_0LC0RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 722918). vm_cast_no_check (eq_refl (Some true)). Qed.
