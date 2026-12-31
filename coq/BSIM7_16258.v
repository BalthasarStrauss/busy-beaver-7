(* BSIM7_16258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32398780538 ops=21075990 p=12 *)
Lemma bsim_16258_00 : halts (TM_from_str "1RB1LA_1RC1RE_0LC0RD_1LD0LA_1RB0RF_1RG0RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
