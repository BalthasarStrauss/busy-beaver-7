(* BSIM7_5915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9803922261403 ops=20872757 p=12 *)
Lemma bsim_5915_00 : halts (TM_from_str "1RB0RG_0RC1RF_0LD0RF_1LE0LE_1LA1LC_0RB0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20872773). vm_cast_no_check (eq_refl (Some true)). Qed.
