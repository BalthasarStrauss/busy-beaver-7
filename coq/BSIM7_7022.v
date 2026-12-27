(* BSIM7_7022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141180715441057 ops=32407801 p=12 *)
Lemma bsim_7022_00 : halts (TM_from_str "1RB0LF_1LC0RG_---0RD_1RF0RE_1LF1RB_1LA1LE_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32407817). vm_cast_no_check (eq_refl (Some true)). Qed.
