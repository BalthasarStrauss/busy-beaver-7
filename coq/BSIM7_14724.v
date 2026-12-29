(* BSIM7_14724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7536143871943 ops=25753237 p=12 *)
Lemma bsim_14724_00 : halts (TM_from_str "1RB0RG_1RC---_1LD1LC_1RE0LC_0RA1RF_0RD1RE_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25753253). vm_cast_no_check (eq_refl (Some true)). Qed.
