(* BSIM7_11493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43357422153637 ops=20977026 p=12 *)
Lemma bsim_11493_00 : halts (TM_from_str "1RB0RB_1RC0RG_1LD0LC_1LE1LC_0LF---_1RA1RB_0LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20977042). vm_cast_no_check (eq_refl (Some true)). Qed.
