(* BSIM7_13804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468405969449 ops=22056722 p=12 *)
Lemma bsim_13804_00 : halts (TM_from_str "1RB0LD_1LC0RD_0RE1LD_0LC0LD_1RE0RF_0RG1RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22056738). vm_cast_no_check (eq_refl (Some true)). Qed.
