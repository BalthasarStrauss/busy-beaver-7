(* BSIM7_12307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39002286226499 ops=26376426 p=12 *)
Lemma bsim_12307_00 : halts (TM_from_str "1RB0LG_0LC1RF_1LA1LD_1LE1LD_1LA---_0RB0RF_1LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26376442). vm_cast_no_check (eq_refl (Some true)). Qed.
