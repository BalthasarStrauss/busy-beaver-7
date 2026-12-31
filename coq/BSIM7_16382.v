(* BSIM7_16382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86604867357 ops=21579280 p=12 *)
Lemma bsim_16382_00 : halts (TM_from_str "1RB1RC_1LB0LC_1RD1LC_1RE1RF_---1RA_0RA1LG_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21579296). vm_cast_no_check (eq_refl (Some true)). Qed.
