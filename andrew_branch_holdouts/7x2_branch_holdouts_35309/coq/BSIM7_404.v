(* BSIM7_404.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10200169199 ops=730837 p=12 *)
Lemma bsim_404_00 : halts (TM_from_str "1RB0RE_1RC1RA_1LD0RB_---1LB_1LB0LF_0LG0LC_0LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 730853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28728507161 ops=737523 p=12 *)
Lemma bsim_404_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE0LG_1RF1LE_1LE0LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 737539). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28728507167 ops=737523 p=12 *)
Lemma bsim_404_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 737539). vm_cast_no_check (eq_refl (Some true)). Qed.
