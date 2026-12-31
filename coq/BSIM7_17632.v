(* BSIM7_17632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5452589019220 ops=21464187 p=12 *)
Lemma bsim_17632_00 : halts (TM_from_str "1RB0LE_1RC0LA_1RD0RA_1LB0RG_0RF1LA_1RD---_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21464203). vm_cast_no_check (eq_refl (Some true)). Qed.
