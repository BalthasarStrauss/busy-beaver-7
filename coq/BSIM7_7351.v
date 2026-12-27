(* BSIM7_7351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9483638445534 ops=20204751 p=12 *)
Lemma bsim_7351_00 : halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1RE1RF_1LB0LG_0LE1RC_0RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20204767). vm_cast_no_check (eq_refl (Some true)). Qed.
