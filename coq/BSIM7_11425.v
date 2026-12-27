(* BSIM7_11425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103789559907955 ops=47307886 p=10 *)
Lemma bsim_11425_00 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_1RC0RD_1LG0RF_0LB1LC_0LA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47307902). vm_cast_no_check (eq_refl (Some true)). Qed.
