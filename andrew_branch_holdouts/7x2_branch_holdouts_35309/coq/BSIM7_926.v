(* BSIM7_926.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004759 ops=1567382 p=12 *)
Lemma bsim_926_00 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE1LE_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567398). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004760 ops=1567382 p=12 *)
Lemma bsim_926_01 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE1RD_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567398). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122941501 ops=1568926 p=12 *)
Lemma bsim_926_02 : halts (TM_from_str "1RB0RA_1LC0LE_1RA1LD_1LE1LF_0LC0RC_0LD0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568942). vm_cast_no_check (eq_refl (Some true)). Qed.
