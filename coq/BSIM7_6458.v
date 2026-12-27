(* BSIM7_6458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51099864041484 ops=30827819 p=12 *)
Lemma bsim_6458_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1RE1LF_0LA1LE_1RC1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827835). vm_cast_no_check (eq_refl (Some true)). Qed.
