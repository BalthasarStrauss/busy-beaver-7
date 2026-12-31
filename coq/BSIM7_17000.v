(* BSIM7_17000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49485623344061 ops=23014324 p=12 *)
Lemma bsim_17000_00 : halts (TM_from_str "1RB1RE_1RC1RA_1LD0LC_1RA1LC_1LF0RB_1RC0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23014340). vm_cast_no_check (eq_refl (Some true)). Qed.
