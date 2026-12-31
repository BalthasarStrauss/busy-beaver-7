(* BSIM7_16326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19649424909 ops=21345339 p=12 *)
Lemma bsim_16326_00 : halts (TM_from_str "1RB0LC_1RC0LB_1LD1LE_0LE0LA_1RF1RG_1LF0RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21345355). vm_cast_no_check (eq_refl (Some true)). Qed.
