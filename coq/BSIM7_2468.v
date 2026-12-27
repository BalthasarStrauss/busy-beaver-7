(* BSIM7_2468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36837554267721 ops=34097745 p=7 *)
Lemma bsim_2468_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_---1RF_1RA0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34097761). vm_cast_no_check (eq_refl (Some true)). Qed.
