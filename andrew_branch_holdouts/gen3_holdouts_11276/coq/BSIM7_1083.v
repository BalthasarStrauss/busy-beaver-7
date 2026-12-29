(* BSIM7_1083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=620944580881425 ops=88587329 p=12 *)
Lemma bsim_1083_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88587345). vm_cast_no_check (eq_refl (Some true)). Qed.
