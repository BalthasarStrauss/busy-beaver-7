(* BSIM7_6116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=468489459954 ops=89346596 p=4 *)
Lemma bsim_6116_00 : halts (TM_from_str "1RB1RD_0RC1LF_0RD1RC_1LE1RF_1LB---_1RA1RG_1LC0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 89346612). vm_cast_no_check (eq_refl (Some true)). Qed.
