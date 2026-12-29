(* BSIM7_11879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116448694236648 ops=31535366 p=12 *)
Lemma bsim_11879_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LF0LG_0LD1LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31535382). vm_cast_no_check (eq_refl (Some true)). Qed.
