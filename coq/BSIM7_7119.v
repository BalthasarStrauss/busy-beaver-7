(* BSIM7_7119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74192849129259 ops=24430882 p=8 *)
Lemma bsim_7119_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LB_1RE0RF_0LD1LG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24430898). vm_cast_no_check (eq_refl (Some true)). Qed.
