(* BSIM7_14545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1511847274999 ops=25220688 p=8 *)
Lemma bsim_14545_00 : halts (TM_from_str "1RB1RF_1RC0RG_0LD---_1LE1LD_0RA0LG_1LG1RA_0LB0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25220704). vm_cast_no_check (eq_refl (Some true)). Qed.
