(* BSIM7_4223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192877630217550 ops=28640550 p=12 *)
Lemma bsim_4223_00 : halts (TM_from_str "1RB---_1RC1RB_0RD1LE_0LE1RG_1LF1RE_1RA0LF_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28640566). vm_cast_no_check (eq_refl (Some true)). Qed.
