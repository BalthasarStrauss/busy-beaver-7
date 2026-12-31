(* BSIM7_17024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13678898555039 ops=23539357 p=12 *)
Lemma bsim_17024_00 : halts (TM_from_str "1RB1LG_0LC0RD_---1LA_1RE1RD_0LF1LB_0LA1LF_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23539373). vm_cast_no_check (eq_refl (Some true)). Qed.
