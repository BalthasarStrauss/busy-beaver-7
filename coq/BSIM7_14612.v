(* BSIM7_14612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77091632793803 ops=25424639 p=12 *)
Lemma bsim_14612_00 : halts (TM_from_str "1RB1LF_0RC0RB_1RD1LA_1LE1RE_0RF0LE_0LD1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25424655). vm_cast_no_check (eq_refl (Some true)). Qed.
