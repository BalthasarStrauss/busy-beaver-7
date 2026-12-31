(* BSIM7_16847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=387028227196700 ops=23135244 p=12 *)
Lemma bsim_16847_00 : halts (TM_from_str "1RB0RD_1LB1LC_1LD0LC_1RE0RG_---1RF_0RA0RE_0RB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23135260). vm_cast_no_check (eq_refl (Some true)). Qed.
