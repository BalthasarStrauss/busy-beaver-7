(* BSIM7_13788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27456359825442 ops=21309269 p=12 *)
Lemma bsim_13788_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1LA_0LE1LE_1RA1LF_1LC0RD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21309285). vm_cast_no_check (eq_refl (Some true)). Qed.
