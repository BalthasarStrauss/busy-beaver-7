(* BSIM7_099.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 99) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83881271541268 ops=27900440 p=8 *)
Lemma bsim_099_00 : halts (TM_from_str "1RB1LG_1LC1RG_1RE0LD_0LB---_0RB1LF_0LE0RA_1LE0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27900456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13704601863294 ops=29505837 p=12 *)
Lemma bsim_099_01 : halts (TM_from_str "1RB1RF_1RC0RB_1LD0RA_1LE0LC_0LA0LE_1RG---_1RG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29505853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66457011676601 ops=33002670 p=12 *)
Lemma bsim_099_02 : halts (TM_from_str "1RB1RD_1RC---_0RD0RC_1LE1LB_0LF1LE_0LA0LG_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33002686). vm_cast_no_check (eq_refl (Some true)). Qed.
