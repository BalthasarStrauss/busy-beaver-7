(* BSIM7_16393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27067089048 ops=21613782 p=8 *)
Lemma bsim_16393_00 : halts (TM_from_str "1RB0RA_1RC0RD_0RD0RF_0LE1LD_1LB1LD_0RF1RG_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21613798). vm_cast_no_check (eq_refl (Some true)). Qed.
