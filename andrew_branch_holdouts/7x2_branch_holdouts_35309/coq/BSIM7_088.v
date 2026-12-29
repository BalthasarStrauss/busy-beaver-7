(* BSIM7_088.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 88) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13231017654 ops=386614 p=12 *)
Lemma bsim_088_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1RD_0RE1LA_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 386630). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13231017654 ops=386614 p=12 *)
Lemma bsim_088_01 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1RD_0RE1LE_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 386630). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13231017632 ops=386614 p=12 *)
Lemma bsim_088_02 : halts (TM_from_str "1RB0LA_0RC1RF_1LC1RD_0RE1LA_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 386630). vm_cast_no_check (eq_refl (Some true)). Qed.
