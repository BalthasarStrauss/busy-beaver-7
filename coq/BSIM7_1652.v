(* BSIM7_1652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32104972520687 ops=22656918 p=10 *)
Lemma bsim_1652_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1RA0LE_---1RF_1RD1RG_0RE0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22656934). vm_cast_no_check (eq_refl (Some true)). Qed.
