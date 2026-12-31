(* BSIM7_16472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28634868717 ops=21451699 p=12 *)
Lemma bsim_16472_00 : halts (TM_from_str "1RB1RD_1RC---_1LC0RA_1RE1RC_1LF1RE_0RD1LG_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21451715). vm_cast_no_check (eq_refl (Some true)). Qed.
