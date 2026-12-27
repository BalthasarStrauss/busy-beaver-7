(* BSIM7_5600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74991374538562 ops=29710732 p=7 *)
Lemma bsim_5600_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RE1LD_1LC0LD_0RG0RA_1RD1RC_1LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29710748). vm_cast_no_check (eq_refl (Some true)). Qed.
