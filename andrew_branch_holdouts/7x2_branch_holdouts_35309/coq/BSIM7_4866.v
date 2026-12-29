(* BSIM7_4866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174825893659 ops=64964321 p=6 *)
Lemma bsim_4866_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 64964337). vm_cast_no_check (eq_refl (Some true)). Qed.
