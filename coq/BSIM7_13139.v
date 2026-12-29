(* BSIM7_13139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82082228513097 ops=23250125 p=12 *)
Lemma bsim_13139_00 : halts (TM_from_str "1RB1RC_1LC0LB_0RD0LB_1RG1LE_1RF---_0LA1RC_0RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23250141). vm_cast_no_check (eq_refl (Some true)). Qed.
