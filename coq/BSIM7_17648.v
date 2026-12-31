(* BSIM7_17648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431690364051 ops=22689528 p=12 *)
Lemma bsim_17648_00 : halts (TM_from_str "1RB0LA_1LC0RC_1LD1LA_1RE0RG_1LE1RF_1LD1RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22689544). vm_cast_no_check (eq_refl (Some true)). Qed.
