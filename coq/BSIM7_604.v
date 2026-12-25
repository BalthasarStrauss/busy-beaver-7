(* BSIM7_604.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201364468865 ops=59457030 p=12 *)
Lemma bsim_604_00 : halts (TM_from_str "1RB0RE_1LC0RG_0LD1LC_1RE0LF_1RA1RD_0LB1LD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59457046). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102765749701 ops=59529980 p=12 *)
Lemma bsim_604_01 : halts (TM_from_str "1RB---_0LC0RD_1LA1LB_0RE1LF_1LD1RE_1LD0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59529996). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=168775499108 ops=59595348 p=12 *)
Lemma bsim_604_02 : halts (TM_from_str "1RB1LC_1LA1RC_1RD0LE_---1RA_1RB0RF_1RE1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59595364). vm_cast_no_check (eq_refl (Some true)). Qed.
