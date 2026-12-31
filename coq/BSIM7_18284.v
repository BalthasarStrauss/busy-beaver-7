(* BSIM7_18284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21076867334 ops=22319222 p=10 *)
Lemma bsim_18284_00 : halts (TM_from_str "1RB0LD_0LC0RC_1RE0LD_1RE1LF_1RA0LB_1LG1LA_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22319238). vm_cast_no_check (eq_refl (Some true)). Qed.
