(* BSIM7_3375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38307907962605 ops=38610619 p=9 *)
Lemma bsim_3375_00 : halts (TM_from_str "1RB1RD_1RC0LA_1LA1LE_1RF1LC_1LG0LC_0RA1RA_---1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38610635). vm_cast_no_check (eq_refl (Some true)). Qed.
