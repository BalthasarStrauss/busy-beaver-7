(* BSIM7_3720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25441087497 ops=27626600 p=8 *)
Lemma bsim_3720_00 : halts (TM_from_str "1RB---_1LB0RC_0RF1LD_1LE1LA_0RD0LC_0LD0RG_1RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27626616). vm_cast_no_check (eq_refl (Some true)). Qed.
