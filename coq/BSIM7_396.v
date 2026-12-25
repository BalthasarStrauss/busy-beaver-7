(* BSIM7_396.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38928843761 ops=23653527 p=12 *)
Lemma bsim_396_00 : halts (TM_from_str "1RB1RD_0LC0RE_1RF1LD_1RB1LG_0LC1RD_1RE---_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38306884338937 ops=30716650 p=12 *)
Lemma bsim_396_01 : halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA0LD_0RA0RF_0RG---_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30716666). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49225028646940 ops=30732802 p=7 *)
Lemma bsim_396_02 : halts (TM_from_str "1RB1LB_1LA0LC_1LB1LD_1LE1LC_1RF0LG_0RC0RF_0LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30732818). vm_cast_no_check (eq_refl (Some true)). Qed.
