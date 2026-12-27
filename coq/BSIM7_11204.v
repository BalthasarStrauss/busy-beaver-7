(* BSIM7_11204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145047027353 ops=46546609 p=12 *)
Lemma bsim_11204_00 : halts (TM_from_str "1RB1RC_1RC1LB_0RD1RE_1LD0LB_1LA0RF_1RG0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.
