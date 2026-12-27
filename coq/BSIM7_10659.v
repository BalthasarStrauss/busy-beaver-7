(* BSIM7_10659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=213982439567014 ops=36811117 p=12 *)
Lemma bsim_10659_00 : halts (TM_from_str "1RB1LG_0RC1LB_1RD0LC_0RE0RF_1LF0RA_0LA---_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36811133). vm_cast_no_check (eq_refl (Some true)). Qed.
