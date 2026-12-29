(* BSIM7_13728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109981789593623 ops=20469473 p=12 *)
Lemma bsim_13728_00 : halts (TM_from_str "1RB1RD_1RC---_0RD0RC_1LE1LF_0LF1LD_0LG0RB_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20469489). vm_cast_no_check (eq_refl (Some true)). Qed.
