(* BSIM7_15281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24656089349 ops=26390685 p=10 *)
Lemma bsim_15281_00 : halts (TM_from_str "1RB0RB_0RC0LE_1LD1RA_1LE0LG_0LF1RC_1RC1LF_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26390701). vm_cast_no_check (eq_refl (Some true)). Qed.
