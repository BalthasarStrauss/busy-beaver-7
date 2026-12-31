(* BSIM7_16333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16704672401875 ops=21406174 p=7 *)
Lemma bsim_16333_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1RG_1RF1LC_1RB0LG_---0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21406190). vm_cast_no_check (eq_refl (Some true)). Qed.
