(* BSIM7_7566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49993300811 ops=24696913 p=12 *)
Lemma bsim_7566_00 : halts (TM_from_str "1RB1LB_0LC1LD_1LA1RC_1RF1RE_1LG0RD_0LA0RB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24696929). vm_cast_no_check (eq_refl (Some true)). Qed.
