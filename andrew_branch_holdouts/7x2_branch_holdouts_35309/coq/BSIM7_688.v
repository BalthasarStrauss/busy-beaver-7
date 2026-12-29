(* BSIM7_688.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904117327 ops=1507563 p=12 *)
Lemma bsim_688_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LG0RD_1LE0RC_0RF1LF_---1LB_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316547 ops=1507563 p=12 *)
Lemma bsim_688_01 : halts (TM_from_str "1RB0RC_1LA0LD_---1LB_1LG1LE_1RF1LB_0RD0RF_0RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316547 ops=1507563 p=12 *)
Lemma bsim_688_02 : halts (TM_from_str "1RB0RC_1LA0LD_---1LB_1LG1LE_1RF1LB_0RD0RF_0RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
