(* BSIM7_10499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38082751572919 ops=44708270 p=12 *)
Lemma bsim_10499_00 : halts (TM_from_str "1RB1RG_1RC1RG_0RD1RF_1RE0LF_1LD0LA_1LD0LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44708286). vm_cast_no_check (eq_refl (Some true)). Qed.
