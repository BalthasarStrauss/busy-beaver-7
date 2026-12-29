(* BSIM7_15091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54220979928 ops=26166416 p=12 *)
Lemma bsim_15091_00 : halts (TM_from_str "1RB0LG_0RC1RA_0LD1LF_1RE1LA_1LC0RG_---1LG_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
