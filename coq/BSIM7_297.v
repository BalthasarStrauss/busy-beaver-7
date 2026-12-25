(* BSIM7_297.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66649402455410 ops=23748390 p=12 *)
Lemma bsim_297_00 : halts (TM_from_str "1RB0RG_1LC---_1RD1LD_1RE0LC_1RA0RF_1LE1RC_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23748406). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301610632985 ops=25172760 p=12 *)
Lemma bsim_297_01 : halts (TM_from_str "1RB1LG_1LC0RA_0LD0RD_1LF0LE_1LB0LE_1RB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_297_02 : halts (TM_from_str "1RB1LG_1LC0RF_0LD0RD_1LA0LE_1LB0LE_1RB0RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
