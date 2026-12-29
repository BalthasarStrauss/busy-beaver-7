(* BSIM7_7510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19820105062 ops=365524790 p=12 *)
Lemma bsim_7510_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA0RA_1LE1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 365524806). vm_cast_no_check (eq_refl (Some true)). Qed.
