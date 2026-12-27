(* BSIM7_6003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247390381019982 ops=33546311 p=12 *)
Lemma bsim_6003_00 : halts (TM_from_str "1RB0LF_1LC0RC_1RD1LC_---1RE_1LF0RF_1RG1LA_1LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33546327). vm_cast_no_check (eq_refl (Some true)). Qed.
