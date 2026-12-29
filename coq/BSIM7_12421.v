(* BSIM7_12421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85844588163 ops=20231534 p=12 *)
Lemma bsim_12421_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_1LE0LE_1LA1RF_0LF0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20231550). vm_cast_no_check (eq_refl (Some true)). Qed.
