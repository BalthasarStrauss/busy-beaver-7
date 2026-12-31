(* BSIM7_17759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301580062040 ops=24883587 p=12 *)
Lemma bsim_17759_00 : halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1LC0LB_0RA0LF_1RC0RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
