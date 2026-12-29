(* BSIM7_5493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148301834081 ops=87892666 p=10 *)
Lemma bsim_5493_00 : halts (TM_from_str "1RB0LA_1RC1LB_0RD0RE_1LA1LF_0RG0LB_1LE1RF_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87892682). vm_cast_no_check (eq_refl (Some true)). Qed.
