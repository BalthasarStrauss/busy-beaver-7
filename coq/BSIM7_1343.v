(* BSIM7_1343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74119081960253 ops=22239439 p=12 *)
Lemma bsim_1343_00 : halts (TM_from_str "1RB1RD_1RC0LB_1LA1RF_---0RE_1LE1LB_1RA0RG_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22239455). vm_cast_no_check (eq_refl (Some true)). Qed.
