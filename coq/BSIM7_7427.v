(* BSIM7_7427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66858881767047 ops=21632179 p=12 *)
Lemma bsim_7427_00 : halts (TM_from_str "1RB0RD_1LC0LF_1LD0LD_1RE0LC_0RB1RG_0RD---_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21632195). vm_cast_no_check (eq_refl (Some true)). Qed.
