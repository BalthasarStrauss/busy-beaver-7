(* BSIM7_2474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1003220680 ops=17138677 p=7 *)
Lemma bsim_2474_00 : ~ halts (TM_from_str "1RB1LE_1LC1RF_1RE0RD_0RF0LB_0RA0RF_1LG1RC_1LB---") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 17138693). vm_cast_no_check (eq_refl (Some false)). Qed.
