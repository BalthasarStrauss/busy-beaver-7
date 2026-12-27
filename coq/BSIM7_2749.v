(* BSIM7_2749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139587438172 ops=30346375 p=10 *)
Lemma bsim_2749_00 : halts (TM_from_str "1RB0RC_0RC0LE_1RD0RG_1LB0RA_0LF0LE_0RA0LB_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30346391). vm_cast_no_check (eq_refl (Some true)). Qed.
