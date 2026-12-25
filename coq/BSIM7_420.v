(* BSIM7_420.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=597974527353 ops=49138428 p=12 *)
Lemma bsim_420_00 : halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_0RB1RE_1RC0RB_0LG---_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49138444). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=174032684220 ops=50162993 p=12 *)
Lemma bsim_420_01 : halts (TM_from_str "1RB0LB_0LC1RD_1RA1LC_1RB0LE_1LF1LD_1RG0LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50163009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=300399312528731 ops=51179295 p=12 *)
Lemma bsim_420_02 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_1LE---_1RC1RA_1LG0LB_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51179311). vm_cast_no_check (eq_refl (Some true)). Qed.
