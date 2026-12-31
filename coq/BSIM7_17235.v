(* BSIM7_17235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23226861998 ops=22319222 p=10 *)
Lemma bsim_17235_00 : halts (TM_from_str "1RB0LD_0LC0RC_1RE0LD_0RB1LF_1RA0LB_1LG1LA_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22319238). vm_cast_no_check (eq_refl (Some true)). Qed.
