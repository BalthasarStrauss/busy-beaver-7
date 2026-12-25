(* BSIM7_917.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23313312938250 ops=22671222 p=12 *)
Lemma bsim_917_00 : halts (TM_from_str "1RB---_1LC0LF_1RG1LD_1LE0LA_0RB1LE_1LB0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22671238). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19791280867027 ops=22742746 p=12 *)
Lemma bsim_917_01 : halts (TM_from_str "1RB---_1LB0RC_0RD1RC_1LE1RG_0LF0LE_0LA1LE_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22742762). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=115568991515431 ops=22859263 p=9 *)
Lemma bsim_917_02 : halts (TM_from_str "1RB0RG_0RC1RC_1RD1RC_1LE0RA_1LB0LF_1LE1RD_---0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859279). vm_cast_no_check (eq_refl (Some true)). Qed.
