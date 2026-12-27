(* BSIM7_4384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10313242063 ops=871663 p=8 *)
Lemma bsim_4384_00 : ~ halts (TM_from_str "1RB1LF_1RC1RB_1LD0RB_1LA0LE_1RF0LC_0LG1RA_---1LE") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 871679). vm_cast_no_check (eq_refl (Some false)). Qed.
