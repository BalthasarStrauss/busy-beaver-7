(* BSIM7_11915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50734108480372 ops=34677558 p=12 *)
Lemma bsim_11915_00 : halts (TM_from_str "1RB---_1LC0LD_0LE1LA_1RF1LC_1LD0RB_0LG0RF_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34677574). vm_cast_no_check (eq_refl (Some true)). Qed.
