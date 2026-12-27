(* BSIM7_11137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42968621866054 ops=39125534 p=8 *)
Lemma bsim_11137_00 : halts (TM_from_str "1RB1LG_1LC1RE_1LF0LD_1LA1RB_0RB1LD_---1RC_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
