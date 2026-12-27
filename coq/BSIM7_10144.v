(* BSIM7_10144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51396471030 ops=32447979 p=12 *)
Lemma bsim_10144_00 : halts (TM_from_str "1RB1LC_0RC0RF_1RD0LA_1LE1RC_1LG0LB_1LE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32447995). vm_cast_no_check (eq_refl (Some true)). Qed.
