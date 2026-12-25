(* BSIM7_289.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333710844241 ops=23359197 p=10 *)
Lemma bsim_289_00 : halts (TM_from_str "1RB0RD_0LC0RF_0RE1LD_1LC0LB_1RG1RA_1RD0RE_1RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23359213). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39000815394199 ops=23926451 p=12 *)
Lemma bsim_289_01 : halts (TM_from_str "1RB---_1RC0RA_1RD0LG_1LE0RB_0LF0LE_1RG1RC_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926467). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14449358102028 ops=24609649 p=8 *)
Lemma bsim_289_02 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LA0LE_1RF1LF_1LC0LG_0LE1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
