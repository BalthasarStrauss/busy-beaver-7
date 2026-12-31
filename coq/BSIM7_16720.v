(* BSIM7_16720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85844588165 ops=20231534 p=12 *)
Lemma bsim_16720_00 : halts (TM_from_str "1RB1LF_1RC0RA_0LD1RB_1LA1RE_1LA0LG_1LD0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20231550). vm_cast_no_check (eq_refl (Some true)). Qed.
