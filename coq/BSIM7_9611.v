(* BSIM7_9611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79189228701536 ops=24452383 p=12 *)
Lemma bsim_9611_00 : halts (TM_from_str "1RB0RB_0RC1RG_0RD0RF_0LE0LA_1LF---_0LG0LF_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24452399). vm_cast_no_check (eq_refl (Some true)). Qed.
