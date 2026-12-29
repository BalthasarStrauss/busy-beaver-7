(* BSIM7_617.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124543060 ops=1507559 p=12 *)
Lemma bsim_617_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_1LA1RG_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507575). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123101654 ops=1507560 p=12 *)
Lemma bsim_617_01 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LG0LF_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023516 ops=1507560 p=12 *)
Lemma bsim_617_02 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
