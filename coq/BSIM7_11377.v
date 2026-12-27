(* BSIM7_11377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208496437800734 ops=47120253 p=9 *)
Lemma bsim_11377_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD0LE_0LC1LA_1RC1RB_1RD1LG_1LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47120269). vm_cast_no_check (eq_refl (Some true)). Qed.
