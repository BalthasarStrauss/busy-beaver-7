(* BSIM7_3556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13623427792144 ops=32282006 p=12 *)
Lemma bsim_3556_00 : halts (TM_from_str "1RB1LE_0RC1RB_1LD0RA_0LE0LG_1LA0LF_0RC0LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32282022). vm_cast_no_check (eq_refl (Some true)). Qed.
