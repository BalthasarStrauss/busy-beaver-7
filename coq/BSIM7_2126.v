(* BSIM7_2126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69378411286821 ops=30175485 p=10 *)
Lemma bsim_2126_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LA_1LG0RA_0LB---_1RG0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30175501). vm_cast_no_check (eq_refl (Some true)). Qed.
