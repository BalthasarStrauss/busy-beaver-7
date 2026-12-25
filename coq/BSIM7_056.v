(* BSIM7_056.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 56) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=379450850559099 ops=53089548 p=12 *)
Lemma bsim_056_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD0RF_1LE1RG_1RA0LE_1RB1LC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53089564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=379450858941699 ops=53089548 p=12 *)
Lemma bsim_056_01 : halts (TM_from_str "1RB1RA_0RC1RD_0LD0RF_1LE1RG_1RF0LE_1RB1LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53089564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=412117309887715 ops=53408319 p=8 *)
Lemma bsim_056_02 : halts (TM_from_str "1RB0LE_1RC---_1LD0RG_0LF0RE_0LA0RC_1LG0LD_0RA0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 53408335). vm_cast_no_check (eq_refl (Some true)). Qed.
