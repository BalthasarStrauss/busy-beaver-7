(* BSIM7_008.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10470689870 ops=240714 p=12 *)
Lemma bsim_008_00 : halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE1RB_---1LF_1RA0LC_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10470749087 ops=240717 p=12 *)
Lemma bsim_008_01 : halts (TM_from_str "1RB0RG_1RC0RB_0RD0LC_1LE0LF_1LF---_1RA0LC_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11738561548 ops=256246 p=12 *)
Lemma bsim_008_02 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_0LG0RD_0RG0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 256262). vm_cast_no_check (eq_refl (Some true)). Qed.
