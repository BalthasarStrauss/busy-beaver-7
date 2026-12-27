(* BSIM7_7128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63358573809097 ops=25637539 p=12 *)
Lemma bsim_7128_00 : halts (TM_from_str "1RB1LE_1RC0LF_0LD0RC_0RB1RE_1LB1LF_0LA0RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25637555). vm_cast_no_check (eq_refl (Some true)). Qed.
