(* BSIM7_10935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48213415090603 ops=46165563 p=8 *)
Lemma bsim_10935_00 : halts (TM_from_str "1RB1RG_1RC0LD_1LD1LA_0RA1LE_0LC0LF_0RA---_0RA0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46165579). vm_cast_no_check (eq_refl (Some true)). Qed.
