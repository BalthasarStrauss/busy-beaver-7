(* BSIM7_16490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062486969959 ops=22019342 p=12 *)
Lemma bsim_16490_00 : halts (TM_from_str "1RB1RF_1RC1RE_0RD1RG_1RE0LA_1LF1RC_0LB0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019358). vm_cast_no_check (eq_refl (Some true)). Qed.
