(* BSIM7_10509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124835106093717 ops=44783463 p=12 *)
Lemma bsim_10509_00 : halts (TM_from_str "1RB1LA_1RC0RG_1LD1RE_0RF0LC_0LD---_0RA1RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44783479). vm_cast_no_check (eq_refl (Some true)). Qed.
