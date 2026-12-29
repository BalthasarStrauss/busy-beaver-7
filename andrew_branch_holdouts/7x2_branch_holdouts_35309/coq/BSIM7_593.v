(* BSIM7_593.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137443674913 ops=1347643 p=12 *)
Lemma bsim_593_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LD_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347659). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137445509850 ops=1347644 p=12 *)
Lemma bsim_593_01 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LA_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347660). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137445509808 ops=1347644 p=12 *)
Lemma bsim_593_02 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0RA_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347660). vm_cast_no_check (eq_refl (Some true)). Qed.
