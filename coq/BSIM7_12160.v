(* BSIM7_12160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583166116580 ops=30682374 p=12 *)
Lemma bsim_12160_00 : halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1LB_1RD1LA_---0RG_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
