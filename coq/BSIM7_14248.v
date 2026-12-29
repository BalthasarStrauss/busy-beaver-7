(* BSIM7_14248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75315188966 ops=22670551 p=9 *)
Lemma bsim_14248_00 : halts (TM_from_str "1RB0RE_0LC0LF_1LD1LB_1RA1LC_1LC0RD_1LG0LC_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22670567). vm_cast_no_check (eq_refl (Some true)). Qed.
