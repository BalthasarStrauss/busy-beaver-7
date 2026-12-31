(* BSIM7_18682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42441806587 ops=23568599 p=12 *)
Lemma bsim_18682_00 : halts (TM_from_str "1RB0LD_1RC1RD_1RD0RC_1RE1LF_1LD1RA_---0LG_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23568615). vm_cast_no_check (eq_refl (Some true)). Qed.
