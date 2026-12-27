(* BSIM7_7255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16182320903718 ops=24850030 p=10 *)
Lemma bsim_7255_00 : halts (TM_from_str "1RB0RE_1LC0LF_1LE1RD_---0RB_1RF0LB_0RC1RG_0RA0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24850046). vm_cast_no_check (eq_refl (Some true)). Qed.
