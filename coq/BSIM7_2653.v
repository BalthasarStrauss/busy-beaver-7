(* BSIM7_2653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33694948404931 ops=34705762 p=12 *)
Lemma bsim_2653_00 : halts (TM_from_str "1RB1RF_1LC1LD_0LD0LB_1RE1LG_0RA---_0RD0RA_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34705778). vm_cast_no_check (eq_refl (Some true)). Qed.
