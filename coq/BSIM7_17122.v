(* BSIM7_17122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39026101832 ops=23774468 p=12 *)
Lemma bsim_17122_00 : halts (TM_from_str "1RB1RC_0LC0LA_0RD1LB_1RE1RC_0LF1RD_---1LG_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23774484). vm_cast_no_check (eq_refl (Some true)). Qed.
