(* BSIM7_10710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35862674550676 ops=44877388 p=12 *)
Lemma bsim_10710_00 : halts (TM_from_str "1RB1LE_1RC0RD_1RD0RA_0LA0LC_0LB1LF_1LG1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44877404). vm_cast_no_check (eq_refl (Some true)). Qed.
