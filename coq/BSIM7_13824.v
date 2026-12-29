(* BSIM7_13824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66227052853 ops=22379077 p=12 *)
Lemma bsim_13824_00 : halts (TM_from_str "1RB1LB_1LA1LC_0LB0RD_1RF1RE_0RC0RB_1RG1LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
