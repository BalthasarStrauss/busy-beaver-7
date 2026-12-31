(* BSIM7_17153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26306497085086 ops=23811279 p=10 *)
Lemma bsim_17153_00 : halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE0RE_0RA0LB_0RD---_0LC1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23811295). vm_cast_no_check (eq_refl (Some true)). Qed.
