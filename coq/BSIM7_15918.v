(* BSIM7_15918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85255184564 ops=27714032 p=12 *)
Lemma bsim_15918_00 : halts (TM_from_str "1RB1LE_1RC0LC_1LB1RD_1RA0RG_1RF0LF_1LA1LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27714048). vm_cast_no_check (eq_refl (Some true)). Qed.
