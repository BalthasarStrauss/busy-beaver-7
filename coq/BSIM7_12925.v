(* BSIM7_12925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66314019321725 ops=41298916 p=7 *)
Lemma bsim_12925_00 : halts (TM_from_str "1RB1RC_1LC1RB_1RD0LC_1RE1RB_0RG0RF_0RD---_1RA0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 41298932). vm_cast_no_check (eq_refl (Some true)). Qed.
