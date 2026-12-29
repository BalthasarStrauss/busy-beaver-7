(* BSIM7_589.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59974141705 ops=1342421 p=12 *)
Lemma bsim_589_00 : halts (TM_from_str "1RB0RF_0LC0RG_1LB1LD_1RE1LC_---1RA_0RA1RF_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1342437). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137443674783 ops=1347638 p=12 *)
Lemma bsim_589_01 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LB_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347654). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137443674783 ops=1347638 p=12 *)
Lemma bsim_589_02 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LE_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347654). vm_cast_no_check (eq_refl (Some true)). Qed.
