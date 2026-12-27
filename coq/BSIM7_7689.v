(* BSIM7_7689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6210949672972 ops=28013138 p=7 *)
Lemma bsim_7689_00 : halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1RA0LC_0RD0RF_0LG1RG_1LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28013154). vm_cast_no_check (eq_refl (Some true)). Qed.
