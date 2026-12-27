(* BSIM7_5865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=358703871929407 ops=36602956 p=7 *)
Lemma bsim_5865_00 : halts (TM_from_str "1RB0RG_1RC0LB_1RD0RF_1LE1LB_1RA0LD_0RA---_1LC1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36602972). vm_cast_no_check (eq_refl (Some true)). Qed.
