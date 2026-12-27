(* BSIM7_3878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92120953753275 ops=33605834 p=12 *)
Lemma bsim_3878_00 : halts (TM_from_str "1RB---_0RC0LC_1LA1LD_1RE0LB_1RF1RD_1LD0RG_0RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.
