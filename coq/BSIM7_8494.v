(* BSIM7_8494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=968240158460 ops=40144047 p=8 *)
Lemma bsim_8494_00 : halts (TM_from_str "1RB---_0RC1RG_0RD1RC_0RE0RF_1LF0RC_0LF0LG_1RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40144063). vm_cast_no_check (eq_refl (Some true)). Qed.
