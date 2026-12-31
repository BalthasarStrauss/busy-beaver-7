(* BSIM7_17513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32691037115195 ops=24628809 p=10 *)
Lemma bsim_17513_00 : halts (TM_from_str "1RB1RC_1RC1LF_0RD1RA_1RE1RG_1LF1RB_0LB0LF_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24628825). vm_cast_no_check (eq_refl (Some true)). Qed.
