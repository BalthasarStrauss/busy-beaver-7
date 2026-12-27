(* BSIM7_3971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46061943485942 ops=29582960 p=12 *)
Lemma bsim_3971_00 : halts (TM_from_str "1RB1RF_1LC0RG_1RF1RD_1LB1LE_1RE0LD_0RF0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29582976). vm_cast_no_check (eq_refl (Some true)). Qed.
