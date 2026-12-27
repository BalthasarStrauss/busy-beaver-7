(* BSIM7_3321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2869403829179 ops=36305839 p=8 *)
Lemma bsim_3321_00 : halts (TM_from_str "1RB0RF_1RC0RF_0RD0RA_0LE1LF_1LA1LC_1LB0LG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36305855). vm_cast_no_check (eq_refl (Some true)). Qed.
