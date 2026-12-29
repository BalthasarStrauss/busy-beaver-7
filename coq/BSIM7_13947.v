(* BSIM7_13947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=457396988151904 ops=23135244 p=12 *)
Lemma bsim_13947_00 : halts (TM_from_str "1RB0RD_1LB1LC_1LD0LC_1RE0RG_---1RF_0RA0RE_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23135260). vm_cast_no_check (eq_refl (Some true)). Qed.
