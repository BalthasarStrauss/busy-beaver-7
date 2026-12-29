(* BSIM7_13924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668944475 ops=23029761 p=12 *)
Lemma bsim_13924_00 : halts (TM_from_str "1RB0LC_0RC1RD_1LA1LD_1LE1RB_---1LF_0LB0RG_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029777). vm_cast_no_check (eq_refl (Some true)). Qed.
