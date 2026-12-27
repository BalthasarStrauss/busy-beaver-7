(* BSIM7_9687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126168290980 ops=33488964 p=12 *)
Lemma bsim_9687_00 : halts (TM_from_str "1RB0LD_1LC1RE_1RD1RA_1LF1LB_1RG0RC_1RG1LD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33488980). vm_cast_no_check (eq_refl (Some true)). Qed.
