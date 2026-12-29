(* BSIM7_15170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72292655457 ops=26182038 p=12 *)
Lemma bsim_15170_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1LE_0LF1LE_0LC1RF_1RA0RG_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26182054). vm_cast_no_check (eq_refl (Some true)). Qed.
