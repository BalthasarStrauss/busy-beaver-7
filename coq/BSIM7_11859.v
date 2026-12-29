(* BSIM7_11859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96800359282616 ops=30659418 p=12 *)
Lemma bsim_11859_00 : halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE0LD_1LB0RB_0RA1LC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30659434). vm_cast_no_check (eq_refl (Some true)). Qed.
