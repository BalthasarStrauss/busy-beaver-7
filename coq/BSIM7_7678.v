(* BSIM7_7678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49028851865 ops=27711579 p=6 *)
Lemma bsim_7678_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB---_0LD1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27711595). vm_cast_no_check (eq_refl (Some true)). Qed.
