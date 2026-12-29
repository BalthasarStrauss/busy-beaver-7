(* BSIM7_037.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 37) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13235347720 ops=300567 p=12 *)
Lemma bsim_037_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RF1LA_1RG0RE_1LF0RC_1LC---_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347718 ops=300567 p=12 *)
Lemma bsim_037_01 : halts (TM_from_str "1RB0LA_1LC1RD_0RG1LA_1RF0RE_1LB0RC_1RA0RF_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347720 ops=300567 p=12 *)
Lemma bsim_037_02 : halts (TM_from_str "1RB0LA_1LC1RD_1LF1LA_1RG0RE_1LF0RC_1LC---_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
