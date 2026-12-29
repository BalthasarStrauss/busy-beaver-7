(* BSIM7_110.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30543330041 ops=438286 p=12 *)
Lemma bsim_110_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE1LD_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 438302). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17245602033 ops=444387 p=12 *)
Lemma bsim_110_01 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 444403). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17245602031 ops=444387 p=12 *)
Lemma bsim_110_02 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 444403). vm_cast_no_check (eq_refl (Some true)). Qed.
