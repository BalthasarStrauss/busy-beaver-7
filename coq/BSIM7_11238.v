(* BSIM7_11238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177014955972 ops=46657867 p=12 *)
Lemma bsim_11238_00 : halts (TM_from_str "1RB1LD_1LC0RA_1RC1LB_0LE0RA_1LF1LC_1RG0RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46657883). vm_cast_no_check (eq_refl (Some true)). Qed.
