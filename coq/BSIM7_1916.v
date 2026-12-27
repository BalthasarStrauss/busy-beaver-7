(* BSIM7_1916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124041112192 ops=27729068 p=12 *)
Lemma bsim_1916_00 : halts (TM_from_str "1RB1LG_1RC1LB_1LD0RE_0RB0RC_1LF0LD_1LA1LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27729084). vm_cast_no_check (eq_refl (Some true)). Qed.
