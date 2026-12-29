(* BSIM7_544.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48724154135 ops=1094945 p=12 *)
Lemma bsim_544_00 : halts (TM_from_str "1RB---_1RC1LG_1RD0RC_0LE0RC_1LB0RF_1LG0LA_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094961). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48723107189 ops=1094945 p=12 *)
Lemma bsim_544_01 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_0LE---_0LF1RB_1RG0RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094961). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65155856602 ops=1100415 p=12 *)
Lemma bsim_544_02 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100431). vm_cast_no_check (eq_refl (Some true)). Qed.
