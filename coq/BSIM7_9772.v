(* BSIM7_9772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64086641808330 ops=42837130 p=10 *)
Lemma bsim_9772_00 : halts (TM_from_str "1RB---_1RC1LE_1LD0RB_0LE0LC_1RF0LG_0RF1RA_0LD0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42837146). vm_cast_no_check (eq_refl (Some true)). Qed.
