(* BSIM7_1638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23848567676 ops=3882435 p=8 *)
Lemma bsim_1638_00 : halts (TM_from_str "1RB---_1RC0LF_0RD0RB_0RE0RB_1LF0LG_1LB0LE_1LE0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 3882451). vm_cast_no_check (eq_refl (Some true)). Qed.
