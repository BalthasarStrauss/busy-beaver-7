(* BSIM7_933.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30122779250827 ops=27261597 p=12 *)
Lemma bsim_933_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_0LE0RG_1LF1RE_1LA0LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27261613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147367164221932 ops=27416178 p=12 *)
Lemma bsim_933_01 : halts (TM_from_str "1RB0LG_0RC0RB_1RD1RB_1LE0RE_1RB0LF_1LA0LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27416194). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40264470383217 ops=27623369 p=12 *)
Lemma bsim_933_02 : halts (TM_from_str "1RB1RF_0RC1RE_1RD1LE_1LE0LE_0RA0LD_1RA1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27623385). vm_cast_no_check (eq_refl (Some true)). Qed.
