(* BSIM7_868.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900433774 ops=1547597 p=12 *)
Lemma bsim_868_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF0RA_1LE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153899793162 ops=1547597 p=12 *)
Lemma bsim_868_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF1LE_1LE0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153899793162 ops=1547597 p=12 *)
Lemma bsim_868_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF1LE_1LE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.
