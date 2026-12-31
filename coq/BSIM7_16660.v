(* BSIM7_16660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184539872407 ops=22730721 p=10 *)
Lemma bsim_16660_00 : halts (TM_from_str "1RB1RB_1RC0LD_1LD---_1RF0LE_1LD1LA_0RE0RG_1RF1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730737). vm_cast_no_check (eq_refl (Some true)). Qed.
