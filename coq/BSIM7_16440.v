(* BSIM7_16440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21990368877989 ops=21911039 p=12 *)
Lemma bsim_16440_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_---1LB_1LC1RA_0LC0RG_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21911055). vm_cast_no_check (eq_refl (Some true)). Qed.
