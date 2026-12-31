(* BSIM7_15804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72070328569 ops=25752745 p=9 *)
Lemma bsim_15804_00 : halts (TM_from_str "1RB1LC_1LA0RG_0RC1LD_1LE---_1LF0LA_1LA1LG_0LE0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25752761). vm_cast_no_check (eq_refl (Some true)). Qed.
