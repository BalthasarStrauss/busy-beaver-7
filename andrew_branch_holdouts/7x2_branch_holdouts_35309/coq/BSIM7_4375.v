(* BSIM7_4375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92699644982905 ops=48629217 p=12 *)
Lemma bsim_4375_00 : halts (TM_from_str "1RB1LG_1RC0LE_1RD1RF_1RE0RA_1LB1LE_1RA0RB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48629233). vm_cast_no_check (eq_refl (Some true)). Qed.
