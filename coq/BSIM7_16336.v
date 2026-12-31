(* BSIM7_16336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33192419563875 ops=21415870 p=10 *)
Lemma bsim_16336_00 : halts (TM_from_str "1RB0LF_0RC1RF_0RD1RE_1LE---_0RA1LA_1RG0LE_1LB1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
