(* BSIM7_15650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50854229706778 ops=27025635 p=12 *)
Lemma bsim_15650_00 : halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1LA1LG_0RG1RF_0RE---_0LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27025651). vm_cast_no_check (eq_refl (Some true)). Qed.
