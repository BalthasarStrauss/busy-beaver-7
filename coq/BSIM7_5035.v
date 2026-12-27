(* BSIM7_5035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132064639400269 ops=29859160 p=12 *)
Lemma bsim_5035_00 : halts (TM_from_str "1RB0LG_0RC1RD_0RD---_1RE0LE_1RF0LB_1LF0RA_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29859176). vm_cast_no_check (eq_refl (Some true)). Qed.
