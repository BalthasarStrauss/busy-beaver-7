(* BSIM7_1520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58212683894 ops=20057909 p=12 *)
Lemma bsim_1520_00 : halts (TM_from_str "1RB1LB_0LC0RD_1LA0LB_1RE1LF_1RC0RE_0LD1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20057925). vm_cast_no_check (eq_refl (Some true)). Qed.
