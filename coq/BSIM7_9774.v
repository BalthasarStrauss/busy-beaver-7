(* BSIM7_9774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179131133874 ops=42846815 p=6 *)
Lemma bsim_9774_00 : halts (TM_from_str "1RB1LB_1LA0RC_0LE0RD_1LE1RC_1RB1LF_0LD0LG_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42846831). vm_cast_no_check (eq_refl (Some true)). Qed.
