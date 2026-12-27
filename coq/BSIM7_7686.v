(* BSIM7_7686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=250593142230969 ops=27916995 p=12 *)
Lemma bsim_7686_00 : halts (TM_from_str "1RB0RC_1RC0LE_1LD0RA_0LB1RA_0LC1LF_0RF1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27917011). vm_cast_no_check (eq_refl (Some true)). Qed.
