(* BSIM7_12623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22379239337 ops=20938580 p=7 *)
Lemma bsim_12623_00 : halts (TM_from_str "1RB0RE_1RC0RG_1RD0RC_1LE1RF_0LA0LD_1LE1RA_---1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20938596). vm_cast_no_check (eq_refl (Some true)). Qed.
