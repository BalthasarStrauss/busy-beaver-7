(* BSIM7_3520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79081885822892 ops=27198448 p=10 *)
Lemma bsim_3520_00 : halts (TM_from_str "1RB0LA_0RC0RC_1LD1RE_1LC1RB_1RF1LA_1RC0RG_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27198464). vm_cast_no_check (eq_refl (Some true)). Qed.
