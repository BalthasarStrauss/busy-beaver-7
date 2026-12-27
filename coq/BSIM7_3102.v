(* BSIM7_3102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135635933105093 ops=37198208 p=7 *)
Lemma bsim_3102_00 : halts (TM_from_str "1RB1RC_1LC0LB_1RD1LB_1RF0RE_0RG0RA_0LD---_0LA1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
