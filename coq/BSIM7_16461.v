(* BSIM7_16461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16681834704166 ops=20924961 p=12 *)
Lemma bsim_16461_00 : halts (TM_from_str "1RB0LF_1RC0LF_1LD1RE_0LA0LC_0RC1RE_1LG0RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20924977). vm_cast_no_check (eq_refl (Some true)). Qed.
