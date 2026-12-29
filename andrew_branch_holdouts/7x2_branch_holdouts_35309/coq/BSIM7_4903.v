(* BSIM7_4903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114983693637 ops=66558220 p=12 *)
Lemma bsim_4903_00 : halts (TM_from_str "1RB---_1LC0LF_0RD0LB_0LA1RE_0RD1RG_1LB0LD_0LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66558236). vm_cast_no_check (eq_refl (Some true)). Qed.
