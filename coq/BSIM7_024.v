(* BSIM7_024.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 24) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105116871493169 ops=30478915 p=12 *)
Lemma bsim_024_00 : halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_---1RE_1RA1RG_1LC1RE_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30478931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15678010499663 ops=30658425 p=12 *)
Lemma bsim_024_01 : halts (TM_from_str "1RB0RB_1RC0RA_0LD1LC_1LE1LB_1RB1LF_1RA1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30658441). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28720599075345 ops=30800084 p=8 *)
Lemma bsim_024_02 : halts (TM_from_str "1RB---_1LC0RG_1RD0LB_1RF0LE_0RA1LF_0LC1RA_0LE0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30800100). vm_cast_no_check (eq_refl (Some true)). Qed.
