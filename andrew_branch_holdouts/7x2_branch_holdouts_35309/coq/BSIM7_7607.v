(* BSIM7_7607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6041933221174011 ops=397381320 p=12 *)
Lemma bsim_7607_00 : halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RE1LF_0RA0RE_1LC1LG_0LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 397381336). vm_cast_no_check (eq_refl (Some true)). Qed.
