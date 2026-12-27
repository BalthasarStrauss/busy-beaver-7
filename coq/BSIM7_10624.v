(* BSIM7_10624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66399663639657 ops=30943941 p=12 *)
Lemma bsim_10624_00 : halts (TM_from_str "1RB1LG_0LC0RA_1RB0LD_1RE0LA_1LF0RE_1LC0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943957). vm_cast_no_check (eq_refl (Some true)). Qed.
