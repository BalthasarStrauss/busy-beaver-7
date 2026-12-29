(* BSIM7_6629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1626690729444874 ops=149385808 p=9 *)
Lemma bsim_6629_00 : halts (TM_from_str "1RB1RF_1RC0LB_1RD---_0RE0RD_1LF1RG_1LB1RA_1RE0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 149385824). vm_cast_no_check (eq_refl (Some true)). Qed.
