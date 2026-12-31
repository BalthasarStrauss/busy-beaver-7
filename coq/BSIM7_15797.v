(* BSIM7_15797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51083039513023 ops=24358031 p=12 *)
Lemma bsim_15797_00 : halts (TM_from_str "1RB0LA_1LC0RC_0RD1LA_1LB1RE_0RF1RC_1LF1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24358047). vm_cast_no_check (eq_refl (Some true)). Qed.
