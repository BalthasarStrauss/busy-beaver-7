(* BSIM7_040.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 40) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11723390081 ops=307798 p=9 *)
Lemma bsim_040_00 : halts (TM_from_str "1RB1RG_1LC0RB_1RD0LC_1RE1RA_0LF1LB_---1LE_1RF1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 307814). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16115846830 ops=309884 p=12 *)
Lemma bsim_040_01 : halts (TM_from_str "1RB---_1LC0RF_0LD1LC_1LE1RD_1LF0LF_1RB1LG_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309900). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16115846832 ops=309884 p=12 *)
Lemma bsim_040_02 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB0LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 309900). vm_cast_no_check (eq_refl (Some true)). Qed.
