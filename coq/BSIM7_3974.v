(* BSIM7_3974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41614928332191 ops=30284885 p=12 *)
Lemma bsim_3974_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RD0LC_1RE1RA_0LA0RF_0RD1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30284901). vm_cast_no_check (eq_refl (Some true)). Qed.
