(* BSIM7_700.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128673746647397 ops=33044055 p=12 *)
Lemma bsim_700_00 : halts (TM_from_str "1RB1RC_1RC---_0RD0RC_1LD1LE_1RF1LF_1LG0LE_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33044071). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19153995052855 ops=33308350 p=12 *)
Lemma bsim_700_01 : halts (TM_from_str "1RB1RF_1LC0LE_---0LD_1LE0RG_0RA1LB_0RA1RG_1RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33308366). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47018296414155 ops=33681215 p=12 *)
Lemma bsim_700_02 : halts (TM_from_str "1RB0LB_1RC1RE_1RD1LG_1LE1RG_1LF1LF_---0LA_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.
