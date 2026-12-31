(* BSIM7_16932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88319474318 ops=23363862 p=12 *)
Lemma bsim_16932_00 : halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1LE0LA_1LF0LG_1RD0LE_1LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23363878). vm_cast_no_check (eq_refl (Some true)). Qed.
