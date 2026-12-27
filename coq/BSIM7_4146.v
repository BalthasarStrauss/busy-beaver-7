(* BSIM7_4146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133439959313323 ops=20130998 p=12 *)
Lemma bsim_4146_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LD0LB_1RA0LA_0LF---_0LD0RG_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20131014). vm_cast_no_check (eq_refl (Some true)). Qed.
