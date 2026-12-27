(* BSIM7_7410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46210429257290 ops=21370701 p=9 *)
Lemma bsim_7410_00 : halts (TM_from_str "1RB0LE_1LC0RC_1RD0RB_1LA0LG_1LF---_0LD0RA_0LB1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21370717). vm_cast_no_check (eq_refl (Some true)). Qed.
