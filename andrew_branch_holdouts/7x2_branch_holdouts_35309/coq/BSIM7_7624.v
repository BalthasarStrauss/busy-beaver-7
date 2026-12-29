(* BSIM7_7624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2965217877377 ops=426862405 p=6 *)
Lemma bsim_7624_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE0LG_1LA0LF_1LE1LB_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 426862421). vm_cast_no_check (eq_refl (Some true)). Qed.
