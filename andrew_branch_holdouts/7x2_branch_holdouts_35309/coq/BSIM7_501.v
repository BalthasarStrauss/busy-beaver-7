(* BSIM7_501.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767252 ops=907440 p=12 *)
Lemma bsim_501_00 : halts (TM_from_str "1RB1RG_0RC0LG_1RD0LA_1LE---_1RA0LF_1LE1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907440 p=12 *)
Lemma bsim_501_01 : halts (TM_from_str "1RB1RG_0RC0LG_1RD0RC_1LE---_1RA0LF_1LE1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907440 p=12 *)
Lemma bsim_501_02 : halts (TM_from_str "1RB1RG_0RC0LG_1RD1RC_1LE---_1RA0LF_1LE1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.
