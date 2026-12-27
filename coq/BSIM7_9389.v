(* BSIM7_9389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193033572861954 ops=42187736 p=12 *)
Lemma bsim_9389_00 : halts (TM_from_str "1RB0LG_1LC1RD_0RF0RD_1LC1RE_0RB1RC_---1LG_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42187752). vm_cast_no_check (eq_refl (Some true)). Qed.
