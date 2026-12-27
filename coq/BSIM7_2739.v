(* BSIM7_2739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31393925818579 ops=28936363 p=12 *)
Lemma bsim_2739_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RE0LD_0LC1LD_1RF0RG_1RA0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28936379). vm_cast_no_check (eq_refl (Some true)). Qed.
