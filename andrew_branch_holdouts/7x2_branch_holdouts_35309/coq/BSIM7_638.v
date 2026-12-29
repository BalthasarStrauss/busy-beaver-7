(* BSIM7_638.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125023532 ops=1507562 p=12 *)
Lemma bsim_638_00 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023530 ops=1507562 p=12 *)
Lemma bsim_638_01 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023528 ops=1507562 p=12 *)
Lemma bsim_638_02 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
