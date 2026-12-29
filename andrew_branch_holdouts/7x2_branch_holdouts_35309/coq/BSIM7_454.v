(* BSIM7_454.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16979921250 ops=836682 p=12 *)
Lemma bsim_454_00 : halts (TM_from_str "1RB---_1LC0RC_1RE1LD_1RB1LF_1RB0RG_1LD0LF_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16979921250 ops=836682 p=12 *)
Lemma bsim_454_01 : halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_0RG0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16979921242 ops=836682 p=12 *)
Lemma bsim_454_02 : halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_1RG0RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836698). vm_cast_no_check (eq_refl (Some true)). Qed.
