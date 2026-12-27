(* BSIM7_4304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47495599232619 ops=24322573 p=12 *)
Lemma bsim_4304_00 : halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RE0LA_0RF1RD_1RB1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24322589). vm_cast_no_check (eq_refl (Some true)). Qed.
