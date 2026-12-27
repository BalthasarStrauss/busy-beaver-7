(* BSIM7_3277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33899723646180 ops=34827503 p=6 *)
Lemma bsim_3277_00 : halts (TM_from_str "1RB1RG_1RC0LB_1LD0RE_1RA1LB_---1RF_0RD1RF_1RD1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34827519). vm_cast_no_check (eq_refl (Some true)). Qed.
