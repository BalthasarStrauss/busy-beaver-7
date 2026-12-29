(* BSIM7_14406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34204391536170 ops=20542404 p=12 *)
Lemma bsim_14406_00 : halts (TM_from_str "1RB0RA_1RC0LF_0RD1RA_1LE1RA_0LB---_0LG0RE_1LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20542420). vm_cast_no_check (eq_refl (Some true)). Qed.
