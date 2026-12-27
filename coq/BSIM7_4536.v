(* BSIM7_4536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52496817856253 ops=22930409 p=8 *)
Lemma bsim_4536_00 : halts (TM_from_str "1RB0RG_1RC1RF_1RD---_1RE1LG_0LB1LE_0LE0RF_0RF1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22930425). vm_cast_no_check (eq_refl (Some true)). Qed.
