(* BSIM7_17278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11694647816 ops=24235927 p=6 *)
Lemma bsim_17278_00 : halts (TM_from_str "1RB0LB_0LC1RD_0RD1LA_1LE---_0RF0LA_1RG1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24235943). vm_cast_no_check (eq_refl (Some true)). Qed.
