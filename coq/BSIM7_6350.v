(* BSIM7_6350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90537824182429 ops=35076930 p=12 *)
Lemma bsim_6350_00 : halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_0LF1LE_0LC0RC_1LG1LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35076946). vm_cast_no_check (eq_refl (Some true)). Qed.
