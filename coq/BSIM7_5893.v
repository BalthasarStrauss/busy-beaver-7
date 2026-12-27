(* BSIM7_5893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80340718678929 ops=36875715 p=4 *)
Lemma bsim_5893_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LD1LC_1LA0LB_1RB0RE_1RC0LG_1LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36875731). vm_cast_no_check (eq_refl (Some true)). Qed.
