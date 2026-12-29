(* BSIM7_11545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47452850233 ops=28726044 p=10 *)
Lemma bsim_11545_00 : halts (TM_from_str "1RB0LE_1RC1LD_0LB0RF_1RA1LC_1RD0LE_0RG1LD_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28726060). vm_cast_no_check (eq_refl (Some true)). Qed.
