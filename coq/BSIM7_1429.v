(* BSIM7_1429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368916146554 ops=23298800 p=10 *)
Lemma bsim_1429_00 : halts (TM_from_str "1RB0LB_1RC0RA_1LD0RB_1LA0LE_0LA0LF_1LG---_0LD0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23298816). vm_cast_no_check (eq_refl (Some true)). Qed.
