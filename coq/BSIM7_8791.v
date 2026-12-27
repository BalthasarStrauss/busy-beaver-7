(* BSIM7_8791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116642860975592 ops=40527821 p=12 *)
Lemma bsim_8791_00 : halts (TM_from_str "1RB1LE_0LC1RC_1LD0RC_1LA1LF_---0LD_1LB0LG_1LC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40527837). vm_cast_no_check (eq_refl (Some true)). Qed.
