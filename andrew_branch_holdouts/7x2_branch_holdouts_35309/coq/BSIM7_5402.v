(* BSIM7_5402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140684642 ops=87855188 p=10 *)
Lemma bsim_5402_00 : halts (TM_from_str "1RB---_1RC1LB_0RD0RG_1LD0RE_1LF1RE_0LG0LB_1LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855204). vm_cast_no_check (eq_refl (Some true)). Qed.
