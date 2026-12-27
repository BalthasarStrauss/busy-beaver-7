(* BSIM7_7269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134177760856252 ops=26929924 p=12 *)
Lemma bsim_7269_00 : halts (TM_from_str "1RB1RC_1LA0RC_1LE0RD_0RB0LA_1LF0LE_1LG1LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26929940). vm_cast_no_check (eq_refl (Some true)). Qed.
