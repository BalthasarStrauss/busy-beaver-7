(* BSIM7_9357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11322004599834 ops=42034378 p=12 *)
Lemma bsim_9357_00 : halts (TM_from_str "1RB0RC_1LC0LC_0RE0LD_1RE0LF_1RA0RG_1LB1LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42034394). vm_cast_no_check (eq_refl (Some true)). Qed.
