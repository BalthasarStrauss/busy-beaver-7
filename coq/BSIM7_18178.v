(* BSIM7_18178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31032256108805 ops=20809914 p=12 *)
Lemma bsim_18178_00 : halts (TM_from_str "1RB1RB_1LC0LB_0RD1LB_1LF1RE_1RC1RD_0RA1RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20809930). vm_cast_no_check (eq_refl (Some true)). Qed.
