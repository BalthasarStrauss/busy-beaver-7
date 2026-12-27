(* BSIM7_2907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56962006469298 ops=36566407 p=12 *)
Lemma bsim_2907_00 : halts (TM_from_str "1RB1LF_0LC1RD_---1LA_1RE0RG_1RF0RG_0LA1RC_0LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36566423). vm_cast_no_check (eq_refl (Some true)). Qed.
