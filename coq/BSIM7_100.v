(* BSIM7_100.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53671670992 ops=33555893 p=12 *)
Lemma bsim_100_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_1LC0LE_0LA0LG_1LA0RC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33555909). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24550757342922 ops=38089265 p=12 *)
Lemma bsim_100_01 : halts (TM_from_str "1RB1RG_1LC0LB_0RD1LB_1LE1RD_1LF0RF_1RA1RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38089281). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=173446827098704 ops=41010650 p=12 *)
Lemma bsim_100_02 : halts (TM_from_str "1RB1LF_1RC1LE_1LD0RC_0LA1LB_0LC1RE_1LG1LD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41010666). vm_cast_no_check (eq_refl (Some true)). Qed.
