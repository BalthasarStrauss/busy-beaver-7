(* BSIM7_17014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197417930664243 ops=23515050 p=12 *)
Lemma bsim_17014_00 : halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_1RF0LE_1RB0LB_1LE---_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23515066). vm_cast_no_check (eq_refl (Some true)). Qed.
