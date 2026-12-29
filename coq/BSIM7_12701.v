(* BSIM7_12701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15678010499663 ops=30658425 p=12 *)
Lemma bsim_12701_00 : halts (TM_from_str "1RB1LF_1RC0RE_0LD1LC_1LA1LB_1RB0RB_1RE1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30658441). vm_cast_no_check (eq_refl (Some true)). Qed.
