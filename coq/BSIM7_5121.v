(* BSIM7_5121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735433713535 ops=24866654 p=12 *)
Lemma bsim_5121_00 : halts (TM_from_str "1RB0RA_1RC0LE_0RD0LD_1RE1LG_1LB1RF_0LB---_0RA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24866670). vm_cast_no_check (eq_refl (Some true)). Qed.
