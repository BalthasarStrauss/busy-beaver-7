(* BSIM7_5281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60662080368 ops=31758657 p=10 *)
Lemma bsim_5281_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD0LC_1LA1RE_0RA0LC_0RG---_0LB1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31758673). vm_cast_no_check (eq_refl (Some true)). Qed.
