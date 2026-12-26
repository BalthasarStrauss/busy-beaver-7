(* BSIM7_1745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98463733881453 ops=25747267 p=12 *)
Lemma bsim_1745_00 : halts (TM_from_str "1RB1RD_1LC1LB_1RF0LD_1RE1RG_0LB---_0RA1LA_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25747283). vm_cast_no_check (eq_refl (Some true)). Qed.
