(* BSIM7_5356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140684637 ops=87855179 p=10 *)
Lemma bsim_5356_00 : halts (TM_from_str "1RB---_1RC1LB_0RD0RG_1LE0RE_1LF1RE_0LG0LB_1LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855195). vm_cast_no_check (eq_refl (Some true)). Qed.
