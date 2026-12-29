(* BSIM7_12244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760959897553 ops=20306528 p=12 *)
Lemma bsim_12244_00 : halts (TM_from_str "1RB---_0LC1RC_1RD1RC_0RE1RF_0LF1RE_1LG0RA_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
