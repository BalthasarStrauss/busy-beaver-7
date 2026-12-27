(* BSIM7_8251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28125621022201 ops=38638554 p=8 *)
Lemma bsim_8251_00 : halts (TM_from_str "1RB0RG_0RC0LB_1LD0RF_0LE1LA_1RF1LD_1RA---_1RC1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38638570). vm_cast_no_check (eq_refl (Some true)). Qed.
