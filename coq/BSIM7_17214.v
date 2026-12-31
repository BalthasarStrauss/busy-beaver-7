(* BSIM7_17214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26388375544635 ops=20254200 p=10 *)
Lemma bsim_17214_00 : halts (TM_from_str "1RB0RE_1RC0RB_1LD0RG_1LA1LE_0RF1LC_---0LC_1RC1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20254216). vm_cast_no_check (eq_refl (Some true)). Qed.
