(* BSIM7_15272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1472156481423 ops=26347735 p=9 *)
Lemma bsim_15272_00 : halts (TM_from_str "1RB0RC_1LC0RA_1LD1RA_1LE---_0RC0LF_1LG0LD_1LB0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26347751). vm_cast_no_check (eq_refl (Some true)). Qed.
