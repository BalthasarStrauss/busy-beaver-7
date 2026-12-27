(* BSIM7_6321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41614936232893 ops=30284885 p=12 *)
Lemma bsim_6321_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RD0LC_1RE1RA_0LA0RF_0RD0RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30284901). vm_cast_no_check (eq_refl (Some true)). Qed.
