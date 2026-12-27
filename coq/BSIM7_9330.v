(* BSIM7_9330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110747532002780 ops=41829199 p=11 *)
Lemma bsim_9330_00 : halts (TM_from_str "1RB---_1RC0LE_0RD1RA_1RE0LC_1LB1LF_0LG1RF_0LB0RB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 41829215). vm_cast_no_check (eq_refl (Some true)). Qed.
