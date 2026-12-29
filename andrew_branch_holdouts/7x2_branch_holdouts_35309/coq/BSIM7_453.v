(* BSIM7_453.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16979921186 ops=836678 p=12 *)
Lemma bsim_453_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836694). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16979921186 ops=836678 p=12 *)
Lemma bsim_453_01 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836694). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16979921182 ops=836678 p=12 *)
Lemma bsim_453_02 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836694). vm_cast_no_check (eq_refl (Some true)). Qed.
