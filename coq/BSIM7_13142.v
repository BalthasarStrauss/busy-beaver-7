(* BSIM7_13142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35704218828576 ops=23519526 p=12 *)
Lemma bsim_13142_00 : halts (TM_from_str "1RB---_1RC0RF_0RD1RA_1RE0LA_1LF1RB_1LG0LF_0RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519542). vm_cast_no_check (eq_refl (Some true)). Qed.
