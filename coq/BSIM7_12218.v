(* BSIM7_12218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103917164507586 ops=38795486 p=12 *)
Lemma bsim_12218_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_0LC1LE_0LF---_1LC0RB_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38795502). vm_cast_no_check (eq_refl (Some true)). Qed.
