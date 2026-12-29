(* BSIM7_11620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186637328278344 ops=40548055 p=12 *)
Lemma bsim_11620_00 : halts (TM_from_str "1RB0RG_0LC0LA_1LF1RD_0RE1RA_1RC0RE_0RB0LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40548071). vm_cast_no_check (eq_refl (Some true)). Qed.
