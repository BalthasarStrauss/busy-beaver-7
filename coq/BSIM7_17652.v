(* BSIM7_17652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46487085139 ops=23092602 p=12 *)
Lemma bsim_17652_00 : halts (TM_from_str "1RB1RF_0LC1LD_1LE1LD_1LC1RG_1RF1LB_---1RA_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23092618). vm_cast_no_check (eq_refl (Some true)). Qed.
