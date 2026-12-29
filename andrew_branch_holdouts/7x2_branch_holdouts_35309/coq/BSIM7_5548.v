(* BSIM7_5548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084119 ops=88783883 p=9 *)
Lemma bsim_5548_00 : halts (TM_from_str "1RB0LC_1RC0RF_1RD1LC_1LC1LE_---1LA_0LE0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783899). vm_cast_no_check (eq_refl (Some true)). Qed.
