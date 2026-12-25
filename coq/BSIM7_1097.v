(* BSIM7_1097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=352304188871 ops=21133320 p=8 *)
Lemma bsim_1097_00 : halts (TM_from_str "1RB0RD_1RC0RG_0LD0RA_1LF0RE_1LD0LC_0RG1LE_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21133336). vm_cast_no_check (eq_refl (Some true)). Qed.
