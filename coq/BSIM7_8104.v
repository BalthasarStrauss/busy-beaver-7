(* BSIM7_8104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3421442924086 ops=35686975 p=10 *)
Lemma bsim_8104_00 : halts (TM_from_str "1RB0RG_0LC1LF_1LE1LD_0LC0LB_1RF1RG_---0RA_1RA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35686991). vm_cast_no_check (eq_refl (Some true)). Qed.
