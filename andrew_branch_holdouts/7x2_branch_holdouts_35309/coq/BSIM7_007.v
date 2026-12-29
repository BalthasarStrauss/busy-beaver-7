(* BSIM7_007.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10470748969 ops=240714 p=12 *)
Lemma bsim_007_00 : halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE0LG_---1LF_1RA0LC_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10470748966 ops=240714 p=12 *)
Lemma bsim_007_01 : halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE0LG_---1LF_1RA0LC_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10470689870 ops=240714 p=12 *)
Lemma bsim_007_02 : halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE1RB_---1LF_1RA0LC_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240730). vm_cast_no_check (eq_refl (Some true)). Qed.
