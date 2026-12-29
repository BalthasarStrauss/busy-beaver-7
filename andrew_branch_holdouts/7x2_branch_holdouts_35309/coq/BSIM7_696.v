(* BSIM7_696.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316533 ops=1507563 p=12 *)
Lemma bsim_696_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LG1LC_---0RF_0RD0RF_0RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902836057 ops=1507563 p=12 *)
Lemma bsim_696_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LG1LC_---0RF_0RD0RF_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597775 ops=1507563 p=12 *)
Lemma bsim_696_02 : halts (TM_from_str "1RB0RC_1LA0LE_---0LD_0RE0RD_1LF1LG_0RG1LC_1RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
