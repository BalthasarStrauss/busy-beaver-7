(* BSIM7_10627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36488678283983 ops=31235664 p=12 *)
Lemma bsim_10627_00 : halts (TM_from_str "1RB1LE_0RC1LE_1LB1RD_1LC0RD_0LF0LG_0LA0LD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31235680). vm_cast_no_check (eq_refl (Some true)). Qed.
