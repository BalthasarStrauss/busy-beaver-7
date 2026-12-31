(* BSIM7_16760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49580323717719 ops=22930409 p=8 *)
Lemma bsim_16760_00 : halts (TM_from_str "1RB0RG_1RC1RF_1RD---_1RE0RG_0LB1LE_0LE0RF_0RF1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22930425). vm_cast_no_check (eq_refl (Some true)). Qed.
