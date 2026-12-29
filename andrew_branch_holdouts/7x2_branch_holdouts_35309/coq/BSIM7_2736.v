(* BSIM7_2736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30180119527682 ops=21679425 p=12 *)
Lemma bsim_2736_00 : halts (TM_from_str "1RB---_1RC0LF_1LD0RA_1RE0LD_0RF1LG_0LC0RE_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21679441). vm_cast_no_check (eq_refl (Some true)). Qed.
