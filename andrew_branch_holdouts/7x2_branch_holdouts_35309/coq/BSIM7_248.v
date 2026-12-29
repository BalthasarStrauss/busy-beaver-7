(* BSIM7_248.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27857212797 ops=506379 p=12 *)
Lemma bsim_248_00 : halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LD0LB_1LB0LB_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506395). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27857212797 ops=506379 p=12 *)
Lemma bsim_248_01 : halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LD0LB_1LB0LB_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506395). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27857449083 ops=506379 p=12 *)
Lemma bsim_248_02 : halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LD1RB_1LB0LB_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506395). vm_cast_no_check (eq_refl (Some true)). Qed.
