(* BSIM7_13832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52657795595009 ops=22416282 p=12 *)
Lemma bsim_13832_00 : halts (TM_from_str "1RB0LB_1LC1RF_1RD0LC_0LA0RE_0RD0RA_0RB0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22416298). vm_cast_no_check (eq_refl (Some true)). Qed.
