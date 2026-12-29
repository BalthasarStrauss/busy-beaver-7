(* BSIM7_455.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16979921250 ops=836682 p=12 *)
Lemma bsim_455_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_0RG0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16979921242 ops=836682 p=12 *)
Lemma bsim_455_01 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 836698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61295435749 ops=837233 p=4 *)
Lemma bsim_455_02 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA0LF_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 837249). vm_cast_no_check (eq_refl (Some true)). Qed.
