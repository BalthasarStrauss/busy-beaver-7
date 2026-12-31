(* BSIM7_16092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158459961238251 ops=20130998 p=12 *)
Lemma bsim_16092_00 : halts (TM_from_str "1RB0RE_1RC1RE_1LD0LF_1RA0LA_0LF---_0LD0RG_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20131014). vm_cast_no_check (eq_refl (Some true)). Qed.
