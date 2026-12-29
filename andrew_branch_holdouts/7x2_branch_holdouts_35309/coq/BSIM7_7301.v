(* BSIM7_7301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1491068016474 ops=271571751 p=6 *)
Lemma bsim_7301_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA0RG_1RA1RC_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 271571767). vm_cast_no_check (eq_refl (Some true)). Qed.
