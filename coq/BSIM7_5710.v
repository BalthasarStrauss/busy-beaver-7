(* BSIM7_5710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270868972354 ops=36310038 p=12 *)
Lemma bsim_5710_00 : halts (TM_from_str "1RB0LC_0LA0RE_1RD1LB_1RA1RD_1LF1RE_---1LG_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36310054). vm_cast_no_check (eq_refl (Some true)). Qed.
