(* BSIM7_1043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181880034328 ops=2153449 p=12 *)
Lemma bsim_1043_00 : halts (TM_from_str "1RB---_1RC0RD_1RD1RB_1RE0LG_0RF1RB_1RG0RA_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2153465). vm_cast_no_check (eq_refl (Some true)). Qed.
