(* BSIM7_2295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=289317375795786 ops=31998148 p=10 *)
Lemma bsim_2295_00 : halts (TM_from_str "1RB0LC_1LC0RB_0LF0RD_1LA1LE_1LA---_0RA1LG_0LA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31998164). vm_cast_no_check (eq_refl (Some true)). Qed.
