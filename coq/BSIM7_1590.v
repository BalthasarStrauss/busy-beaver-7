(* BSIM7_1590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633010 ops=24826835 p=12 *)
Lemma bsim_1590_00 : halts (TM_from_str "1RB0RE_1RC0LE_0RD1LF_1RE0RA_1LB1RF_0LB0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
