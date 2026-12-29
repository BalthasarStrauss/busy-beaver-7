(* BSIM7_13691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15420766175944 ops=20874970 p=7 *)
Lemma bsim_13691_00 : halts (TM_from_str "1RB1RC_1LB0LC_1RD0LC_1RE---_0RB0RF_0RG0RE_1RA1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20874986). vm_cast_no_check (eq_refl (Some true)). Qed.
