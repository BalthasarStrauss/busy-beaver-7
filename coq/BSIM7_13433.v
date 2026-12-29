(* BSIM7_13433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50244458771 ops=37004894 p=8 *)
Lemma bsim_13433_00 : halts (TM_from_str "1RB0LA_0RC1RB_1LC0LD_1LE1LD_1LF0RB_1LA0LG_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37004910). vm_cast_no_check (eq_refl (Some true)). Qed.
