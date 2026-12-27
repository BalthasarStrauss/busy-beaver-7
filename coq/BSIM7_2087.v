(* BSIM7_2087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441746371275 ops=29850333 p=12 *)
Lemma bsim_2087_00 : halts (TM_from_str "1RB0RD_1RC1RB_0RD0RF_1LE1LD_1LA1LC_1RG0LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.
