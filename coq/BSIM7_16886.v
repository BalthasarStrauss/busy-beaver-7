(* BSIM7_16886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17872185448415 ops=23288689 p=12 *)
Lemma bsim_16886_00 : halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RE0LA_0RB0RA_0LD0RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23288705). vm_cast_no_check (eq_refl (Some true)). Qed.
