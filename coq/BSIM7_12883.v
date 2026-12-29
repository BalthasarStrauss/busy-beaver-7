(* BSIM7_12883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1170448066562 ops=34640454 p=6 *)
Lemma bsim_12883_00 : halts (TM_from_str "1RB1RF_1LC1RD_0LD0RB_1LE0RA_1RF0LC_1RA0RG_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34640470). vm_cast_no_check (eq_refl (Some true)). Qed.
