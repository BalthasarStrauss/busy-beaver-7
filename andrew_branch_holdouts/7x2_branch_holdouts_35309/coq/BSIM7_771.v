(* BSIM7_771.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123121500098 ops=1512875 p=12 *)
Lemma bsim_771_00 : halts (TM_from_str "1RB1LE_1RC0RB_0RD0LF_0LE0LG_1LF1LD_0LA0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121019632 ops=1512875 p=12 *)
Lemma bsim_771_01 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_0LA0RA_1LD1LF_0LE0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996265 ops=1512876 p=12 *)
Lemma bsim_771_02 : halts (TM_from_str "1RB0RA_1LC1LE_0LD0RD_1RA1LB_0LG1RF_---0LC_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512892). vm_cast_no_check (eq_refl (Some true)). Qed.
