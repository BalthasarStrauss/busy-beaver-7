(* BSIM7_141.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387364708 ops=477849 p=12 *)
Lemma bsim_141_00 : halts (TM_from_str "1RB---_1LC1RA_0LD0LB_1LE0RB_1RF1LC_0LG0RF_0RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477865). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387059920 ops=477849 p=12 *)
Lemma bsim_141_01 : halts (TM_from_str "1RB---_1LC1RA_0LD0LB_1LE0RB_1RF1LC_0RG0RF_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477865). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387364706 ops=477850 p=12 *)
Lemma bsim_141_02 : halts (TM_from_str "1RB---_1LC1LA_0LD0LB_1LE0RB_1RF1LC_0LG0RF_0RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477866). vm_cast_no_check (eq_refl (Some true)). Qed.
