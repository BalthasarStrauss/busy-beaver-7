(* BSIM7_525.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12714369278 ops=1044939 p=12 *)
Lemma bsim_525_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LG_0RB1RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1044955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369296 ops=1044939 p=12 *)
Lemma bsim_525_01 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LG_0RB1RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1044955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369278 ops=1044939 p=12 *)
Lemma bsim_525_02 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LG_0RB1RF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1044955). vm_cast_no_check (eq_refl (Some true)). Qed.
