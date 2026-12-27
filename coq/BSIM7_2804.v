(* BSIM7_2804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33525194271741 ops=35148684 p=12 *)
Lemma bsim_2804_00 : halts (TM_from_str "1RB---_0LC1LB_1RF0LD_1RE1LC_0RB0RF_1RG0RA_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35148700). vm_cast_no_check (eq_refl (Some true)). Qed.
