(* BSIM7_1836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35206978504570 ops=26762285 p=12 *)
Lemma bsim_1836_00 : halts (TM_from_str "1RB---_1RC0RC_1LD1RB_1RF1LE_1LB1LD_1RA1RG_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26762301). vm_cast_no_check (eq_refl (Some true)). Qed.
