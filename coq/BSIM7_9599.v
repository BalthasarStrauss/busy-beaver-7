(* BSIM7_9599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172892082252 ops=23087363 p=12 *)
Lemma bsim_9599_00 : halts (TM_from_str "1RB1LE_0RC0RD_1LA0RE_1RC1LF_0RF0LG_0LB0LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23087379). vm_cast_no_check (eq_refl (Some true)). Qed.
