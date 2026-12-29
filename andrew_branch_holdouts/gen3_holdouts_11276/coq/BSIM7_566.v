(* BSIM7_566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111871065130998 ops=19884404 p=12 *)
Lemma bsim_566_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LC0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 19884420). vm_cast_no_check (eq_refl (Some true)). Qed.
