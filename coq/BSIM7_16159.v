(* BSIM7_16159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68068861009073 ops=20606565 p=12 *)
Lemma bsim_16159_00 : halts (TM_from_str "1RB1RF_1LC0RG_1LF1RD_0LE1LD_1LB0LC_1RA0RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20606581). vm_cast_no_check (eq_refl (Some true)). Qed.
