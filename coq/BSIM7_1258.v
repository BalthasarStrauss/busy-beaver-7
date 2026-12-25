(* BSIM7_1258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2704413188010 ops=22609893 p=10 *)
Lemma bsim_1258_00 : halts (TM_from_str "1RB0RG_0LC0LE_1LA1LD_1LB0RF_0LD1RF_0RA---_0RA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22609909). vm_cast_no_check (eq_refl (Some true)). Qed.
