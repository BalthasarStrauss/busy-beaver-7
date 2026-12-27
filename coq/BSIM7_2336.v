(* BSIM7_2336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119702914812521 ops=32506527 p=12 *)
Lemma bsim_2336_00 : halts (TM_from_str "1RB1RE_1RC1LF_1LD0LC_1RE1LC_---1RF_1LG0RC_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32506543). vm_cast_no_check (eq_refl (Some true)). Qed.
