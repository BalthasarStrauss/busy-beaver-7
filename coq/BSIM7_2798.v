(* BSIM7_2798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24988190399320 ops=35094496 p=7 *)
Lemma bsim_2798_00 : halts (TM_from_str "1RB0LB_1RC0LB_0RD---_0RE0RA_1RF0LG_1LG1RG_0LA0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35094512). vm_cast_no_check (eq_refl (Some true)). Qed.
