(* BSIM7_16078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25615382297862 ops=20023214 p=12 *)
Lemma bsim_16078_00 : halts (TM_from_str "1RB0LE_0RC1LG_1RD1LE_0LA1RC_1LF0RD_0LB0LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20023230). vm_cast_no_check (eq_refl (Some true)). Qed.
