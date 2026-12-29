(* BSIM7_15510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10768246437117 ops=26617704 p=8 *)
Lemma bsim_15510_00 : halts (TM_from_str "1RB0LF_1LC0RG_1RE1RD_0RA1RC_0LF0LA_0LA1LF_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26617720). vm_cast_no_check (eq_refl (Some true)). Qed.
