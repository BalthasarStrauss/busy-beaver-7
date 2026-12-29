(* BSIM7_11611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7204685033431 ops=38742257 p=8 *)
Lemma bsim_11611_00 : halts (TM_from_str "1RB---_0LC1RE_1RD0LD_1LC1LB_0LD0RF_1RG1RA_0LG0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38742273). vm_cast_no_check (eq_refl (Some true)). Qed.
