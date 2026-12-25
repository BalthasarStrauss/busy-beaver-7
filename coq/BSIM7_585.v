(* BSIM7_585.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162800145060 ops=53213319 p=12 *)
Lemma bsim_585_00 : halts (TM_from_str "1RB0LE_1RC1RA_1RD0RE_1LE1RG_0LF1LA_1LB1RD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53213335). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=262496546442 ops=53396587 p=12 *)
Lemma bsim_585_01 : halts (TM_from_str "1RB0RD_1RC---_1LD1LG_1RA0LE_1RF1LE_1LG1RG_0RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53396603). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=206069009040 ops=53734023 p=12 *)
Lemma bsim_585_02 : halts (TM_from_str "1RB1LD_1RC1LE_0LA1RF_0LA1LE_1LD1RG_0RG1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53734039). vm_cast_no_check (eq_refl (Some true)). Qed.
