(* BSIM7_7698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41285634407632 ops=28171775 p=10 *)
Lemma bsim_7698_00 : halts (TM_from_str "1RB0RF_1LC0RD_1RF1LD_0LE0LC_0RA1RB_1RE0RG_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28171791). vm_cast_no_check (eq_refl (Some true)). Qed.
