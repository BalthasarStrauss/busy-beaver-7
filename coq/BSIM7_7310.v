(* BSIM7_7310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310879709381 ops=31968731 p=12 *)
Lemma bsim_7310_00 : halts (TM_from_str "1RB---_1LC0LB_1LD1LA_0LE1LD_1RF1LC_0RG0RF_1RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31968747). vm_cast_no_check (eq_refl (Some true)). Qed.
