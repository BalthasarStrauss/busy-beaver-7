(* BSIM7_14387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88744739237326 ops=25022521 p=12 *)
Lemma bsim_14387_00 : halts (TM_from_str "1RB0RG_1LB1RC_1RE0LD_0RE0LC_1RF0RA_0RB0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25022537). vm_cast_no_check (eq_refl (Some true)). Qed.
