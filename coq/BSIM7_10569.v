(* BSIM7_10569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40625455999088 ops=24287229 p=5 *)
Lemma bsim_10569_00 : halts (TM_from_str "1RB0LB_0LC1LF_1LE1RD_0RC0RD_1LA1RC_0LG0RG_---1RE") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24287245). vm_cast_no_check (eq_refl (Some true)). Qed.
