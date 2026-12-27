(* BSIM7_8501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9931657298667 ops=40173951 p=12 *)
Lemma bsim_8501_00 : halts (TM_from_str "1RB0LB_0LC---_1LE1RD_0RC0RD_1LF0LD_1LG0LE_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40173967). vm_cast_no_check (eq_refl (Some true)). Qed.
