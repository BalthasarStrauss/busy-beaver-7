(* BSIM7_3953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1172373827489 ops=26461795 p=8 *)
Lemma bsim_3953_00 : halts (TM_from_str "1RB0RE_1LC1RC_0LA0LD_1RA0LC_0RF---_1RG0RD_1LB1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26461811). vm_cast_no_check (eq_refl (Some true)). Qed.
