(* BSIM7_4117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696812811297 ops=33605835 p=12 *)
Lemma bsim_4117_00 : halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1RE0LF_0LF---_0LB0RF_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605851). vm_cast_no_check (eq_refl (Some true)). Qed.
