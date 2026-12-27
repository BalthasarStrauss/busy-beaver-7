(* BSIM7_2203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561199 ops=31002132 p=12 *)
Lemma bsim_2203_00 : halts (TM_from_str "1RB1LC_1LA0LF_0LD1RE_0RE1LB_1RC1RD_0LG1LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002148). vm_cast_no_check (eq_refl (Some true)). Qed.
