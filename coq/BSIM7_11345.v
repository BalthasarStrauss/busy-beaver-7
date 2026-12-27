(* BSIM7_11345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174912172817410 ops=46972556 p=9 *)
Lemma bsim_11345_00 : halts (TM_from_str "1RB0LA_1RC---_0RD1LE_1LE1RC_1LF0RE_0LG0LC_1RG1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46972572). vm_cast_no_check (eq_refl (Some true)). Qed.
