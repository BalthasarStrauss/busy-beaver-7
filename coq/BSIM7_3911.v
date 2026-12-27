(* BSIM7_3911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61422917292461 ops=21769090 p=12 *)
Lemma bsim_3911_00 : halts (TM_from_str "1RB1RC_0LC1LB_1RD0RC_1LE1LA_0LF0LD_1RG0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21769106). vm_cast_no_check (eq_refl (Some true)). Qed.
