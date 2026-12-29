(* BSIM7_249.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27857449083 ops=506379 p=12 *)
Lemma bsim_249_00 : halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LD1RB_1LB0LB_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506395). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27857212797 ops=506379 p=12 *)
Lemma bsim_249_01 : halts (TM_from_str "1RB---_1RC0LG_1LD1RB_1LB0LE_0LC1LF_1LE0LE_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506395). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27857212797 ops=506379 p=12 *)
Lemma bsim_249_02 : halts (TM_from_str "1RB---_1RC0LG_1LD1RB_1LB0LE_0LC1LF_1LE0LE_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506395). vm_cast_no_check (eq_refl (Some true)). Qed.
