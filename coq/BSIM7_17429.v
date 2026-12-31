(* BSIM7_17429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=844196708422 ops=24412626 p=12 *)
Lemma bsim_17429_00 : halts (TM_from_str "1RB0LF_0RC1RE_1RD0LA_1RE1RG_1LA0RG_0LA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24412642). vm_cast_no_check (eq_refl (Some true)). Qed.
