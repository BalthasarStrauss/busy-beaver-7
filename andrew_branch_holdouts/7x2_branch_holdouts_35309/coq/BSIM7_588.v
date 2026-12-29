(* BSIM7_588.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59974141705 ops=1342421 p=12 *)
Lemma bsim_588_00 : halts (TM_from_str "1RB0RF_0LC0RG_1LB1LD_1RE1LC_---1RA_0RA1RF_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1342437). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59974141705 ops=1342421 p=12 *)
Lemma bsim_588_01 : halts (TM_from_str "1RB0RF_0LC0RG_1LB1LD_1RE1LC_---1RA_0RA1RF_0RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1342437). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59974141705 ops=1342421 p=12 *)
Lemma bsim_588_02 : halts (TM_from_str "1RB0RF_0LC0RG_1LB1LD_1RE1LC_---1RA_0RA1RF_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1342437). vm_cast_no_check (eq_refl (Some true)). Qed.
