(* BSIM7_928.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92341765698 ops=1568926 p=12 *)
Lemma bsim_928_00 : halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0LE0LD_0LF1LD_0RA1RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568942). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343847711 ops=1568933 p=12 *)
Lemma bsim_928_01 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE0LG_1LF1LD_0LA0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343207103 ops=1568933 p=12 *)
Lemma bsim_928_02 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE0LG_1LF1LD_0LA1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.
