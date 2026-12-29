(* BSIM7_15244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81507190121217 ops=25600633 p=12 *)
Lemma bsim_15244_00 : halts (TM_from_str "1RB0LA_0RC1RC_0RD1RE_1LD1LA_1RG1RF_0RA1RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25600649). vm_cast_no_check (eq_refl (Some true)). Qed.
