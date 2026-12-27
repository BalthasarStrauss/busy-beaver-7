(* BSIM7_11093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31214971133913 ops=31191034 p=4 *)
Lemma bsim_11093_00 : halts (TM_from_str "1RB0LD_0RC0RG_1LC1RD_1RE0LA_1RB0RF_1LA---_1RA1LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31191050). vm_cast_no_check (eq_refl (Some true)). Qed.
