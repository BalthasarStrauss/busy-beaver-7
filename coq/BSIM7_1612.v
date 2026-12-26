(* BSIM7_1612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26893351370448 ops=24903050 p=12 *)
Lemma bsim_1612_00 : halts (TM_from_str "1RB1RE_0RC1RG_1RD1RD_0LE0RD_1RA1LF_1LE0LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24903066). vm_cast_no_check (eq_refl (Some true)). Qed.
