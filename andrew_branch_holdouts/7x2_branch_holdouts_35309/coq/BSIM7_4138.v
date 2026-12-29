(* BSIM7_4138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8818129373140 ops=44716647 p=6 *)
Lemma bsim_4138_00 : halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1LB0LE_1LF0LC_1LC0LG_0LF1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44716663). vm_cast_no_check (eq_refl (Some true)). Qed.
