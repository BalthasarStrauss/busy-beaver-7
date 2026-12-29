(* BSIM7_12031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42175867125239 ops=32111641 p=12 *)
Lemma bsim_12031_00 : halts (TM_from_str "1RB0LE_0RC1RG_1RD0RC_1LA0LB_1LF1LF_0LF0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32111657). vm_cast_no_check (eq_refl (Some true)). Qed.
