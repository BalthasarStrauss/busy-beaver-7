(* BSIM7_17508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52825032547649 ops=24604420 p=10 *)
Lemma bsim_17508_00 : halts (TM_from_str "1RB0RG_1RC1LE_1LD1LF_---1RE_0LC1LC_1LG0LB_1RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24604436). vm_cast_no_check (eq_refl (Some true)). Qed.
