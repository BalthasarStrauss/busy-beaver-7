(* BSIM7_1577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205292375015 ops=24738191 p=12 *)
Lemma bsim_1577_00 : halts (TM_from_str "1RB1RE_1LB0LC_1RD1LC_1LA1RF_1RG0RB_1RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24738207). vm_cast_no_check (eq_refl (Some true)). Qed.
