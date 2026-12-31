(* BSIM7_17472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44746558091 ops=22201004 p=12 *)
Lemma bsim_17472_00 : halts (TM_from_str "1RB0RB_1LC1RE_---1LD_0LE0LG_1RA0RF_1LD1RF_1RF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22201020). vm_cast_no_check (eq_refl (Some true)). Qed.
