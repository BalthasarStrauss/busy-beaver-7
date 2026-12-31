(* BSIM7_16365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23742772786 ops=20663527 p=12 *)
Lemma bsim_16365_00 : halts (TM_from_str "1RB1RG_1RC1RA_1LD1RE_0LF0LC_0RC0RF_1RA0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20663543). vm_cast_no_check (eq_refl (Some true)). Qed.
