(* BSIM7_10319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92649758725606 ops=44016505 p=12 *)
Lemma bsim_10319_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RB1RE_1RF0RB_0RG---_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44016521). vm_cast_no_check (eq_refl (Some true)). Qed.
