(* BSIM7_12654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26857524505648 ops=25505246 p=12 *)
Lemma bsim_12654_00 : halts (TM_from_str "1RB0LG_0LC1RF_0RA1RD_1LE1RC_---1LF_0RD1LG_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25505262). vm_cast_no_check (eq_refl (Some true)). Qed.
