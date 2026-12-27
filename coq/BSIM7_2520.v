(* BSIM7_2520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17386435993784 ops=20050883 p=12 *)
Lemma bsim_2520_00 : halts (TM_from_str "1RB---_1LC1RD_0RD1RC_1RE1LG_1RF0RG_0RB1RA_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20050899). vm_cast_no_check (eq_refl (Some true)). Qed.
