(* BSIM7_7544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38859050767857 ops=24142626 p=10 *)
Lemma bsim_7544_00 : halts (TM_from_str "1RB1RC_1LC0RF_0RD0LD_1LE1RG_0LF0LE_1RA1LE_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24142642). vm_cast_no_check (eq_refl (Some true)). Qed.
