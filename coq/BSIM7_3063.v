(* BSIM7_3063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106976184619217 ops=36660858 p=12 *)
Lemma bsim_3063_00 : halts (TM_from_str "1RB1LG_1RC0LF_1RD1RE_0RE---_1RF1RA_0LB1RG_1LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36660874). vm_cast_no_check (eq_refl (Some true)). Qed.
