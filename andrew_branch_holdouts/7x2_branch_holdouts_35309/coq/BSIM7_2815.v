(* BSIM7_2815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38085925496728 ops=24018106 p=12 *)
Lemma bsim_2815_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24018122). vm_cast_no_check (eq_refl (Some true)). Qed.
