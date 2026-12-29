(* BSIM7_13057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62941622927 ops=32619454 p=12 *)
Lemma bsim_13057_00 : halts (TM_from_str "1RB1LE_0LC1LE_1RE1LD_1LC1LE_0LD1RF_0RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32619470). vm_cast_no_check (eq_refl (Some true)). Qed.
