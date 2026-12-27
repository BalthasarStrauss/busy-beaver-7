(* BSIM7_10245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104274923736306 ops=43889319 p=12 *)
Lemma bsim_10245_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RG_0RA---_0RA0RG_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889335). vm_cast_no_check (eq_refl (Some true)). Qed.
