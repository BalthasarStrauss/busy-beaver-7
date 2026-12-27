(* BSIM7_11471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50672998399 ops=47474621 p=6 *)
Lemma bsim_11471_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1LA1LB_0LG1LD_1RB0RF_---1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47474637). vm_cast_no_check (eq_refl (Some true)). Qed.
