(* BSIM7_6360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41146311593281 ops=36828420 p=6 *)
Lemma bsim_6360_00 : halts (TM_from_str "1RB1LA_1RC1LC_1RD1RE_0LA0RF_0RG0LB_1RC---_0RD0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36828436). vm_cast_no_check (eq_refl (Some true)). Qed.
