(* BSIM7_14699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26840408260852 ops=24431273 p=12 *)
Lemma bsim_14699_00 : halts (TM_from_str "1RB0LD_0RC---_0RD1RB_1LE1RF_0RE0LF_1LG0LC_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24431289). vm_cast_no_check (eq_refl (Some true)). Qed.
