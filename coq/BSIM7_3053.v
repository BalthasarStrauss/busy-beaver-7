(* BSIM7_3053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111765773483153 ops=35860978 p=9 *)
Lemma bsim_3053_00 : halts (TM_from_str "1RB---_1RC1RF_1LD1RB_0LF0RE_0RC1RE_1RA0LG_0LG0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35860994). vm_cast_no_check (eq_refl (Some true)). Qed.
