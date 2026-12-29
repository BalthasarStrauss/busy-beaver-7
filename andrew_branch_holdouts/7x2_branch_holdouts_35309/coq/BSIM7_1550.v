(* BSIM7_1550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174137687239 ops=2921405 p=8 *)
Lemma bsim_1550_00 : halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0RB_1RB1LF_1LE0LG_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2921421). vm_cast_no_check (eq_refl (Some true)). Qed.
