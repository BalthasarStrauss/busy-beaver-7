(* BSIM7_972.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28178988572 ops=1909068 p=12 *)
Lemma bsim_972_00 : halts (TM_from_str "1RB1LG_0LC0RA_1RD1LB_1LE---_1RD0LF_1LA0LA_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1909084). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28178988573 ops=1909068 p=12 *)
Lemma bsim_972_01 : halts (TM_from_str "1RB1LG_0LC0RA_1RD1LB_1LE---_1RG0LF_1LA0LA_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1909084). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=192506467353 ops=1911920 p=12 *)
Lemma bsim_972_02 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1LE1RC_0LB1LE_1RE0LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1911936). vm_cast_no_check (eq_refl (Some true)). Qed.
