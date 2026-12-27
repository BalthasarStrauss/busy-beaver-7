(* BSIM7_8138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=441559351022367 ops=36379303 p=12 *)
Lemma bsim_8138_00 : halts (TM_from_str "1RB1RA_1LC0RD_1LA0LC_1RE0RG_1RG0RF_1LG---_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36379319). vm_cast_no_check (eq_refl (Some true)). Qed.
