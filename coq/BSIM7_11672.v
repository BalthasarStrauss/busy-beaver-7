(* BSIM7_11672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=267405005969584 ops=47551508 p=8 *)
Lemma bsim_11672_00 : halts (TM_from_str "1RB---_1LC0LD_0RE1RD_0RG1RC_1LF1RA_0LG0LF_1RC0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47551524). vm_cast_no_check (eq_refl (Some true)). Qed.
