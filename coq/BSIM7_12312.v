(* BSIM7_12312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41202989414067 ops=26867491 p=12 *)
Lemma bsim_12312_00 : halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LE0RD_0LF0LA_0RC1LB_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26867507). vm_cast_no_check (eq_refl (Some true)). Qed.
