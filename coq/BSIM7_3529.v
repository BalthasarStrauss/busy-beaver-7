(* BSIM7_3529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57005588192789 ops=28569324 p=7 *)
Lemma bsim_3529_00 : halts (TM_from_str "1RB0LA_0LC---_1RC1RD_1RE0LB_0RF0RG_1LF0LA_0RD0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28569340). vm_cast_no_check (eq_refl (Some true)). Qed.
