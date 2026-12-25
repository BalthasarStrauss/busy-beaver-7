(* BSIM7_1441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56884160126 ops=23519349 p=12 *)
Lemma bsim_1441_00 : halts (TM_from_str "1RB0LB_1LA1LC_1LD1RC_---1LE_0LG0RF_1LB1RE_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519365). vm_cast_no_check (eq_refl (Some true)). Qed.
