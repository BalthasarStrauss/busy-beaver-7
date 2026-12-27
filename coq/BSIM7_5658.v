(* BSIM7_5658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040018229788 ops=35728438 p=12 *)
Lemma bsim_5658_00 : halts (TM_from_str "1RB1RA_1RC0LE_0RD1RF_0LE0RG_1LB1LE_1RC0RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728454). vm_cast_no_check (eq_refl (Some true)). Qed.
