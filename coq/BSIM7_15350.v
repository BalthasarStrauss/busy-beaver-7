(* BSIM7_15350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43996655798079 ops=26401367 p=12 *)
Lemma bsim_15350_00 : halts (TM_from_str "1RB1LF_0LB1RC_1RD---_0RE1RA_1LF0RG_0LA0LF_0RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26401383). vm_cast_no_check (eq_refl (Some true)). Qed.
