(* BSIM7_4915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=527517494601122 ops=68567784 p=12 *)
Lemma bsim_4915_00 : halts (TM_from_str "1RB0RA_1LC1LD_1RB0LB_1LG1LE_1LF0RG_1RA0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68567800). vm_cast_no_check (eq_refl (Some true)). Qed.
