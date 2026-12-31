(* BSIM7_16476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45305537871 ops=21936094 p=12 *)
Lemma bsim_16476_00 : halts (TM_from_str "1RB1LA_1LC1LD_1RE1RA_1RF0LB_---0RC_1RG0LG_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21936110). vm_cast_no_check (eq_refl (Some true)). Qed.
