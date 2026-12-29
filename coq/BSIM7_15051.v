(* BSIM7_15051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66231808603367 ops=23493137 p=8 *)
Lemma bsim_15051_00 : halts (TM_from_str "1RB0RG_1RC1RF_1LD1RE_1LB0LD_0RA1RD_1RB1RC_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23493153). vm_cast_no_check (eq_refl (Some true)). Qed.
