(* BSIM7_998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=565369144171516 ops=35489533 p=12 *)
Lemma bsim_998_00 : halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1RE1LB_1LC0LD_0LE0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35489549). vm_cast_no_check (eq_refl (Some true)). Qed.
