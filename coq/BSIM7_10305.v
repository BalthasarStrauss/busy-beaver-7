(* BSIM7_10305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208700822391 ops=43987303 p=12 *)
Lemma bsim_10305_00 : halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE0LE_0LA1LC_0RA1RC_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43987319). vm_cast_no_check (eq_refl (Some true)). Qed.
