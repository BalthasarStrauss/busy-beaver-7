(* BSIM7_3695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17205277928277 ops=25395127 p=12 *)
Lemma bsim_3695_00 : halts (TM_from_str "1RB0RB_1RC0LE_0LD1RF_1RA1LB_0LB1LE_0RD1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25395143). vm_cast_no_check (eq_refl (Some true)). Qed.
