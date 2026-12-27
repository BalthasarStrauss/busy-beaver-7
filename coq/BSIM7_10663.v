(* BSIM7_10663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144678319483529 ops=37198208 p=7 *)
Lemma bsim_10663_00 : halts (TM_from_str "1RB1RC_1LC0LB_0RD1LB_1RG1LE_1RF0RA_1LC0RE_0LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
