(* BSIM7_817.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900914195 ops=1547596 p=12 *)
Lemma bsim_817_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900914197 ops=1547596 p=12 *)
Lemma bsim_817_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900914199 ops=1547596 p=12 *)
Lemma bsim_817_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
