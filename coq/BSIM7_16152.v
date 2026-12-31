(* BSIM7_16152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23563863434794 ops=20573122 p=12 *)
Lemma bsim_16152_00 : halts (TM_from_str "1RB1RE_0LC0RD_1LA1LB_1LC0RG_0RA1LF_1LD0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20573138). vm_cast_no_check (eq_refl (Some true)). Qed.
