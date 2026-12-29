(* BSIM7_1728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=828961126804 ops=4520058 p=8 *)
Lemma bsim_1728_00 : ~ halts (TM_from_str "1RB1RE_0LC0RA_---0LD_1LA0LG_1LC0RF_1RA0RA_1LD1LE") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 4520074). vm_cast_no_check (eq_refl (Some false)). Qed.
