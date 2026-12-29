(* BSIM7_12840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=774842675990 ops=29214468 p=12 *)
Lemma bsim_12840_00 : halts (TM_from_str "1RB0LD_1RC0RF_0LA0RA_0LE1LD_1LA1RF_0RG---_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29214484). vm_cast_no_check (eq_refl (Some true)). Qed.
