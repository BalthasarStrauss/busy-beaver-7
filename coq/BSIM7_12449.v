(* BSIM7_12449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89846940624907 ops=22792362 p=12 *)
Lemma bsim_12449_00 : halts (TM_from_str "1RB0LD_0RC0RG_1RD0RA_1RE0LB_1LF1RA_1LC0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792378). vm_cast_no_check (eq_refl (Some true)). Qed.
