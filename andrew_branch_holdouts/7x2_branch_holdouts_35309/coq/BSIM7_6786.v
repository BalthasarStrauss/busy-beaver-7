(* BSIM7_6786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10774989865 ops=203655700 p=12 *)
Lemma bsim_6786_00 : halts (TM_from_str "1RB0RG_0LC0RB_0RA1LD_0LE1LF_1LB0LA_1LA1LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 203655716). vm_cast_no_check (eq_refl (Some true)). Qed.
