(* BSIM7_6480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1837455724252 ops=20300402 p=10 *)
Lemma bsim_6480_00 : halts (TM_from_str "1RB0RF_1LC1RG_1LF0LD_1RE1LC_1RD---_1RA0LC_1LB0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20300418). vm_cast_no_check (eq_refl (Some true)). Qed.
