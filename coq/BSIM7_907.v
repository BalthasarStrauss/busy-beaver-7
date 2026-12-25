(* BSIM7_907.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=286533264949745 ops=43384725 p=12 *)
Lemma bsim_907_00 : halts (TM_from_str "1RB0RD_0LC0RF_1RC1LD_1LE0RA_1LB0LB_0LB1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43384741). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=128946871334 ops=43499570 p=6 *)
Lemma bsim_907_01 : ~ halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0LF1RF_1LC1RG_1RE---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 43499586). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=101571963198234 ops=43740792 p=12 *)
Lemma bsim_907_02 : halts (TM_from_str "1RB0LD_1LC0LE_1LA1LD_1LC0RG_1LC1RF_0RE0RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
