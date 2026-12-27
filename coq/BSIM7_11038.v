(* BSIM7_11038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107632408199617 ops=23187186 p=12 *)
Lemma bsim_11038_00 : halts (TM_from_str "1RB0LA_0RC1RF_1LC1RD_0RE1LA_1RA0RB_1LA1RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23187202). vm_cast_no_check (eq_refl (Some true)). Qed.
