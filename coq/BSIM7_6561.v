(* BSIM7_6561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44021003147809 ops=30098682 p=10 *)
Lemma bsim_6561_00 : halts (TM_from_str "1RB0RD_1LC1LB_1RD0LB_1LD1RE_0RF1RF_1RG1RA_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30098698). vm_cast_no_check (eq_refl (Some true)). Qed.
