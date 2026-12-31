(* BSIM7_18059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28634868729 ops=21451699 p=12 *)
Lemma bsim_18059_00 : halts (TM_from_str "1RB1RC_1LA---_1RE1RD_1LD0RA_1LF1RE_0RC1LG_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21451715). vm_cast_no_check (eq_refl (Some true)). Qed.
