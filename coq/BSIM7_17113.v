(* BSIM7_17113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38004592291252 ops=23718780 p=12 *)
Lemma bsim_17113_00 : halts (TM_from_str "1RB---_0RC0RC_0RD0LD_1LE1RF_1LF0LE_1RC1RG_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23718796). vm_cast_no_check (eq_refl (Some true)). Qed.
