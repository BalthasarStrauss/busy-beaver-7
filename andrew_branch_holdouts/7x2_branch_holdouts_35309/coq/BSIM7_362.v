(* BSIM7_362.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25451415654 ops=687557 p=12 *)
Lemma bsim_362_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 687573). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25452289458 ops=687566 p=12 *)
Lemma bsim_362_01 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC0LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 687582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48238576004 ops=692940 p=12 *)
Lemma bsim_362_02 : halts (TM_from_str "1RB---_1RC0LA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 692956). vm_cast_no_check (eq_refl (Some true)). Qed.
