(* BSIM7_3302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47565462250 ops=28865606 p=12 *)
Lemma bsim_3302_00 : halts (TM_from_str "1RB---_1RC1LG_0RD0RB_1RE0LA_1LF1RB_1RA1LE_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28865622). vm_cast_no_check (eq_refl (Some true)). Qed.
