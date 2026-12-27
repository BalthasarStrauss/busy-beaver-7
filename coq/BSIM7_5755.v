(* BSIM7_5755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46282925327836 ops=24318976 p=12 *)
Lemma bsim_5755_00 : halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1RE0RD_0RA0RF_0RB0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24318992). vm_cast_no_check (eq_refl (Some true)). Qed.
