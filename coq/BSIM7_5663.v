(* BSIM7_5663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11476248211992 ops=35781139 p=10 *)
Lemma bsim_5663_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD0RG_1LA---_1LE0LF_1LB0LB_1RF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35781155). vm_cast_no_check (eq_refl (Some true)). Qed.
