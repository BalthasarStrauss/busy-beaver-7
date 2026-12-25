(* BSIM7_009.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36613612013 ops=23227628 p=12 *)
Lemma bsim_009_00 : halts (TM_from_str "1RB1LB_1LC0RC_0LE1RD_---1LE_1RA0LF_1LC1RG_0RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42668950624 ops=23519284 p=12 *)
Lemma bsim_009_01 : halts (TM_from_str "1RB1LA_1LC1RD_---1RA_0LC0LE_1RF1LD_1RG1RC_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35130640607354 ops=23542350 p=12 *)
Lemma bsim_009_02 : halts (TM_from_str "1RB0LF_1RC0RA_1RD1LE_0LC0RB_1LC1LF_1LD1LG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23542366). vm_cast_no_check (eq_refl (Some true)). Qed.
