(* BSIM7_591.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153740003607 ops=55177104 p=12 *)
Lemma bsim_591_00 : halts (TM_from_str "1RB1RE_0LC0RF_1RD1LC_1RA1LE_1LF0LD_1RB1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55177120). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153739990845 ops=55182814 p=12 *)
Lemma bsim_591_01 : halts (TM_from_str "1RB1LD_1LC1RB_1LE1RD_1RE0RC_1LF1LG_1RC0LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55182830). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=181786386240 ops=55228455 p=12 *)
Lemma bsim_591_02 : halts (TM_from_str "1RB1RC_0LC0RD_0RA1LD_1LE0LA_1RF1LG_---1RB_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55228471). vm_cast_no_check (eq_refl (Some true)). Qed.
