(* BSIM7_13762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33192403621379 ops=21415870 p=10 *)
Lemma bsim_13762_00 : halts (TM_from_str "1RB0LG_0RC1RD_1LA1RF_1RE---_0LF1RF_0RA1LA_0LB0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
