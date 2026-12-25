(* BSIM7_632.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010245256351 ops=20926115 p=12 *)
Lemma bsim_632_00 : halts (TM_from_str "1RB---_1LC1RG_1RB0RD_1RG1RE_1LF1RA_0LD0LF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926131). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30892966394458 ops=20965274 p=12 *)
Lemma bsim_632_01 : halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_0RE1RD_0LB1RA_0RD0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20965290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64745841306 ops=21075677 p=12 *)
Lemma bsim_632_02 : halts (TM_from_str "1RB1LD_0LC1LE_1LA1RC_0LC0LE_0LG0LF_1RF0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.
