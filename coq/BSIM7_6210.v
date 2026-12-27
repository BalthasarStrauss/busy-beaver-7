(* BSIM7_6210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=617431122331 ops=37764007 p=5 *)
Lemma bsim_6210_00 : halts (TM_from_str "1RB0LA_1RC1RF_0LD0RG_1RA1LE_0RB1LA_1LC0RB_---1RD") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 37764023). vm_cast_no_check (eq_refl (Some true)). Qed.
