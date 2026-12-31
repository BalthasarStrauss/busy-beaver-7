(* BSIM7_17027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83881539122449 ops=23548466 p=9 *)
Lemma bsim_17027_00 : halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0LD_1RF0LG_0RG0RA_1RB0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.
