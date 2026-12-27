(* BSIM7_2153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118747400507223 ops=30483225 p=10 *)
Lemma bsim_2153_00 : halts (TM_from_str "1RB0LC_1LA1RE_0RD1LD_1LB0LF_0RD0RB_0RB1LG_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30483241). vm_cast_no_check (eq_refl (Some true)). Qed.
