(* BSIM7_17645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21183763824943 ops=22586401 p=12 *)
Lemma bsim_17645_00 : halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1LB0LF_1RA1LD_1LA0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22586417). vm_cast_no_check (eq_refl (Some true)). Qed.
