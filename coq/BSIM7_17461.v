(* BSIM7_17461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29155551292 ops=21092913 p=12 *)
Lemma bsim_17461_00 : halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1LA0LB_0LB1LF_1RG1LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092929). vm_cast_no_check (eq_refl (Some true)). Qed.
