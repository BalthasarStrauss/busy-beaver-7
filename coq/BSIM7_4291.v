(* BSIM7_4291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47454106551 ops=23539240 p=12 *)
Lemma bsim_4291_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_0LC0LB_0RB0RC_0LG1LE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23539256). vm_cast_no_check (eq_refl (Some true)). Qed.
