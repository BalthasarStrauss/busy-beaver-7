(* BSIM7_2442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15386548734559 ops=33730700 p=12 *)
Lemma bsim_2442_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1RA_0LE0LG_1LF1LD_0RC0LF_0LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33730716). vm_cast_no_check (eq_refl (Some true)). Qed.
