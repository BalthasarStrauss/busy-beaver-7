(* BSIM7_5057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73567879689215 ops=33009836 p=10 *)
Lemma bsim_5057_00 : halts (TM_from_str "1RB0RG_1LC0RD_1LA1LB_---1LE_0LE1RF_0RA0RF_1RE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33009852). vm_cast_no_check (eq_refl (Some true)). Qed.
