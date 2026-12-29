(* BSIM7_5564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824204 ops=88783883 p=9 *)
Lemma bsim_5564_00 : halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA1RD_1RE1LF_1LA1LF_1LB0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783899). vm_cast_no_check (eq_refl (Some true)). Qed.
