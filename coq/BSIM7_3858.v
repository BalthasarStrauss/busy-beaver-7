(* BSIM7_3858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=213520939425390 ops=30949464 p=12 *)
Lemma bsim_3858_00 : halts (TM_from_str "1RB1LG_1LC0LD_1RF1LA_1LB0RE_1LF0RF_1LD0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30949480). vm_cast_no_check (eq_refl (Some true)). Qed.
