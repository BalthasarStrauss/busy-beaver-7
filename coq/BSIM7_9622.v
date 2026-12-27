(* BSIM7_9622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55539402239 ops=25196919 p=6 *)
Lemma bsim_9622_00 : halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0RC_0RD1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25196935). vm_cast_no_check (eq_refl (Some true)). Qed.
