(* BSIM7_8063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176613132229255 ops=30222348 p=12 *)
Lemma bsim_8063_00 : halts (TM_from_str "1RB0LA_0LB1LC_1RD1RC_0RG0RE_0RF1RA_1LA---_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30222364). vm_cast_no_check (eq_refl (Some true)). Qed.
