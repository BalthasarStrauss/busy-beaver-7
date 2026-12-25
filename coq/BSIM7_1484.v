(* BSIM7_1484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66039669075369 ops=24053144 p=12 *)
Lemma bsim_1484_00 : halts (TM_from_str "1RB1LF_0LC1RD_1LA1LB_1RE0RC_1RC0RB_0RC0LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24053160). vm_cast_no_check (eq_refl (Some true)). Qed.
