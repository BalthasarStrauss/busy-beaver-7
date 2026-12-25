(* BSIM7_1345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31052218717994 ops=22643008 p=12 *)
Lemma bsim_1345_00 : halts (TM_from_str "1RB1RF_1LC0LB_1RD0LB_1RE0RC_0RA1RE_0RD0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22643024). vm_cast_no_check (eq_refl (Some true)). Qed.
