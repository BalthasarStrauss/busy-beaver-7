(* BSIM7_5844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178765728385 ops=35066893 p=12 *)
Lemma bsim_5844_00 : halts (TM_from_str "1RB0LE_1RC1RC_1RD1RA_1LE0RB_1LF1RE_---0LG_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35066909). vm_cast_no_check (eq_refl (Some true)). Qed.
