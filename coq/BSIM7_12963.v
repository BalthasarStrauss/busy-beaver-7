(* BSIM7_12963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30573543055818 ops=21737845 p=10 *)
Lemma bsim_12963_00 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_1RE0LA_0RF1RA_1RG1RC_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21737861). vm_cast_no_check (eq_refl (Some true)). Qed.
