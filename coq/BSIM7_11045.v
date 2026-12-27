(* BSIM7_11045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86618473104667 ops=23907253 p=12 *)
Lemma bsim_11045_00 : halts (TM_from_str "1RB1LD_1RC0LB_0RD0RG_1RE1LA_0RF1LA_1LF1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23907269). vm_cast_no_check (eq_refl (Some true)). Qed.
