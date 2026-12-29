(* BSIM7_14097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102370908497 ops=23620760 p=12 *)
Lemma bsim_14097_00 : halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_1RE1LE_0LG1RA_---1LC_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620776). vm_cast_no_check (eq_refl (Some true)). Qed.
