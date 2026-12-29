(* BSIM7_11667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50686428333 ops=47543011 p=6 *)
Lemma bsim_11667_00 : halts (TM_from_str "1RB1RE_1LC0RD_1LE1LA_1RA0RD_1RA0LF_1LG1LC_---1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47543027). vm_cast_no_check (eq_refl (Some true)). Qed.
