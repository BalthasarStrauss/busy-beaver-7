(* BSIM7_9552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=431008690217589 ops=42664123 p=10 *)
Lemma bsim_9552_00 : halts (TM_from_str "1RB1RD_0LC1LD_0LE1LD_1RE0LB_1LD0RF_1RA0RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664139). vm_cast_no_check (eq_refl (Some true)). Qed.
