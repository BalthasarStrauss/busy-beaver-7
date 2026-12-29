(* BSIM7_549.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65157254740 ops=1100420 p=12 *)
Lemma bsim_549_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100436). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65157254738 ops=1100420 p=12 *)
Lemma bsim_549_01 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100436). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65157254749 ops=1100421 p=12 *)
Lemma bsim_549_02 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC0LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100437). vm_cast_no_check (eq_refl (Some true)). Qed.
