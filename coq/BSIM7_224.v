(* BSIM7_224.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183363030562671 ops=53647942 p=7 *)
Lemma bsim_224_00 : halts (TM_from_str "1RB0RE_1RC0RD_1LD1LC_1RE0LC_0RF1RA_1RG0RD_1LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 53647958). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=220798085747 ops=83492136 p=12 *)
Lemma bsim_224_01 : halts (TM_from_str "1RB0RC_1LC1LE_1LD1RC_1LF0LB_1RA1LE_---0LG_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83492152). vm_cast_no_check (eq_refl (Some true)). Qed.
