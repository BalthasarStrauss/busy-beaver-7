(* BSIM7_16955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88478320212 ops=23429338 p=12 *)
Lemma bsim_16955_00 : halts (TM_from_str "1RB1RE_1LC0RA_1RG0LD_1LA0RF_---0LD_0LB1LF_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23429354). vm_cast_no_check (eq_refl (Some true)). Qed.
