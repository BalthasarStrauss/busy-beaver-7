(* BSIM7_3937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140601779821690 ops=24887486 p=12 *)
Lemma bsim_3937_00 : halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_1LC0RE_0LC0RA_0RD0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24887502). vm_cast_no_check (eq_refl (Some true)). Qed.
