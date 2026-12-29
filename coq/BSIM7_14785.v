(* BSIM7_14785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301679417917 ops=24246707 p=12 *)
Lemma bsim_14785_00 : halts (TM_from_str "1RB---_1LB0RC_1LE0RD_1RC0LA_0LG0RF_1LC0LF_1LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
