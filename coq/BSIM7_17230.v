(* BSIM7_17230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16172331388006 ops=21782339 p=12 *)
Lemma bsim_17230_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD1LG_1LB0LE_1RA1LF_0LC1LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21782355). vm_cast_no_check (eq_refl (Some true)). Qed.
