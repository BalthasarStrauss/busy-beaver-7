(* BSIM7_7837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9808673016738648 ops=491530298 p=12 *)
Lemma bsim_7837_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491530314). vm_cast_no_check (eq_refl (Some true)). Qed.
