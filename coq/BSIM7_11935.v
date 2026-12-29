(* BSIM7_11935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16661636648777 ops=20616209 p=12 *)
Lemma bsim_11935_00 : halts (TM_from_str "1RB0RE_1LC0RG_1LD1LC_1RE0LC_0RA1RF_1RE0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20616225). vm_cast_no_check (eq_refl (Some true)). Qed.
