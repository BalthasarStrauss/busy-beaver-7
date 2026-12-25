(* BSIM7_064.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 64) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195455465112 ops=61122394 p=12 *)
Lemma bsim_064_00 : halts (TM_from_str "1RB1RF_1RC0RD_1LD1LF_1RG1RE_0RA1LE_1RA0LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61122410). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144155088077571 ops=61246816 p=12 *)
Lemma bsim_064_01 : halts (TM_from_str "1RB0LA_0RC1RE_1LD1RD_1LE0RB_1RG1LF_0LD0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61246832). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=134681352699756 ops=61436421 p=10 *)
Lemma bsim_064_02 : halts (TM_from_str "1RB1LF_0RC0RG_0RD1RC_1RE---_1LA0LE_1LE0RA_1RA1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 61436437). vm_cast_no_check (eq_refl (Some true)). Qed.
