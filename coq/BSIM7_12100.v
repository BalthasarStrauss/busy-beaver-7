(* BSIM7_12100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29106296059070 ops=22983870 p=10 *)
Lemma bsim_12100_00 : halts (TM_from_str "1RB1LC_1RC0RG_1RD0LC_1LA1LE_0RB1RF_---0RA_0RE1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22983886). vm_cast_no_check (eq_refl (Some true)). Qed.
