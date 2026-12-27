(* BSIM7_7607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54747381248206 ops=25820331 p=8 *)
Lemma bsim_7607_00 : halts (TM_from_str "1RB1LB_1RC0LD_1LA0LF_0LC0LE_1RA0RA_1LG1RG_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25820347). vm_cast_no_check (eq_refl (Some true)). Qed.
