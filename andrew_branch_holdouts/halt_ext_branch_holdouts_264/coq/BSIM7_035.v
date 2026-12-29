(* BSIM7_035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 35) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8624048735 ops=30756628 p=12 *)
Lemma bsim_035_00 : halts (TM_from_str "1RB1LA_1LC1RC_1LE1RD_0RF0RB_0LA1LE_0LG1RE_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30756644). vm_cast_no_check (eq_refl (Some true)). Qed.
