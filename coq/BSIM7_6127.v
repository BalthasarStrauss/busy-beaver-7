(* BSIM7_6127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70132972250 ops=25633862 p=12 *)
Lemma bsim_6127_00 : halts (TM_from_str "1RB0RE_1RC1RF_0LD1LA_0RE1LD_0RG0LF_1RA1LE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
