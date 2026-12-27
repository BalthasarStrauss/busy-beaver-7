(* BSIM7_3376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18935093062489 ops=38622805 p=10 *)
Lemma bsim_3376_00 : halts (TM_from_str "1RB0LC_1LA0RE_0RD1LB_1RA1RC_0RD1RF_0RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38622821). vm_cast_no_check (eq_refl (Some true)). Qed.
