(* BSIM7_16044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=51032036670012 ops=20737780 p=8 *)
Lemma bsim_16044_00 : ~ halts (TM_from_str "1RB0LG_1LC1RD_1RB1LD_1RE0LC_0RC0RF_1RG1RA_---1RC") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 20737796). vm_cast_no_check (eq_refl (Some false)). Qed.
