(* BSIM7_7472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2423371444284 ops=355626490 p=6 *)
Lemma bsim_7472_00 : halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RE1LC_1RG1RF_0RD---_1RA0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 355626506). vm_cast_no_check (eq_refl (Some true)). Qed.
