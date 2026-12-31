(* BSIM7_18463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88330868236 ops=23363862 p=12 *)
Lemma bsim_18463_00 : halts (TM_from_str "1RB0LG_1RC1LA_0RD0RB_1LE0LA_1LF1RD_---0LE_1LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23363878). vm_cast_no_check (eq_refl (Some true)). Qed.
