(* BSIM7_7127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52652306491 ops=25633864 p=12 *)
Lemma bsim_7127_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LE0LF_1RA0LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633880). vm_cast_no_check (eq_refl (Some true)). Qed.
