(* BSIM7_4907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79301488279 ops=66872857 p=8 *)
Lemma bsim_4907_00 : halts (TM_from_str "1RB0LE_1LC0RB_1RD0LD_1LA1RB_1RE0LF_0LG1LA_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 66872873). vm_cast_no_check (eq_refl (Some true)). Qed.
