(* BSIM7_16555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123052147352474 ops=20477204 p=12 *)
Lemma bsim_16555_00 : halts (TM_from_str "1RB0RF_1RC0LC_1LD0RA_0LA0RE_---0LC_1LC1RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20477220). vm_cast_no_check (eq_refl (Some true)). Qed.
