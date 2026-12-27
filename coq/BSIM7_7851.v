(* BSIM7_7851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74846543272 ops=32468262 p=12 *)
Lemma bsim_7851_00 : halts (TM_from_str "1RB0RC_1LC1RB_0LG0LD_1LE1LG_1RF1RD_---0RA_1RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32468278). vm_cast_no_check (eq_refl (Some true)). Qed.
