(* BSIM7_8605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081194693453 ops=31533807 p=12 *)
Lemma bsim_8605_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_0LE1LG_0RA0RF_1RF0LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31533823). vm_cast_no_check (eq_refl (Some true)). Qed.
