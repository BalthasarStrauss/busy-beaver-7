(* BSIM7_5039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638085739823 ops=70668036 p=12 *)
Lemma bsim_5039_00 : halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1RE0LD_0RF0RC_0LB1RA_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
