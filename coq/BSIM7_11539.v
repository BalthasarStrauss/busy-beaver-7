(* BSIM7_11539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18348266895 ops=28213668 p=4 *)
Lemma bsim_11539_00 : halts (TM_from_str "1RB1LE_0LC1RA_1RD1LC_0RF0LA_0LC0RC_0RA1RG_0RC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 28213684). vm_cast_no_check (eq_refl (Some true)). Qed.
