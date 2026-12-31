(* BSIM7_18371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32568346219638 ops=23025853 p=12 *)
Lemma bsim_18371_00 : halts (TM_from_str "1RB1LD_0LC0LB_1RE1RD_1LB---_0RF1RC_1RG0LC_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23025869). vm_cast_no_check (eq_refl (Some true)). Qed.
