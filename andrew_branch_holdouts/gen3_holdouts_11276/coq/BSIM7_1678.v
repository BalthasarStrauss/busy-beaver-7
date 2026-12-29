(* BSIM7_1678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18273972393398322 ops=508888595 p=12 *)
Lemma bsim_1678_00 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 508888611). vm_cast_no_check (eq_refl (Some true)). Qed.
