(* BSIM7_7708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16313111616912 ops=28647068 p=12 *)
Lemma bsim_7708_00 : halts (TM_from_str "1RB0LC_1LA0RD_0LD1LF_1RE1LB_1RB0RG_0LD---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28647084). vm_cast_no_check (eq_refl (Some true)). Qed.
