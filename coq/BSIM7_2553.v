(* BSIM7_2553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43585119366744 ops=23438599 p=8 *)
Lemma bsim_2553_00 : halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE1LC_0LG1RA_1RC1LD_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23438615). vm_cast_no_check (eq_refl (Some true)). Qed.
