(* BSIM7_12816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36875890356847 ops=25364350 p=7 *)
Lemma bsim_12816_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LF1LD_0LE---_1LA1LE_0RG0LG_1LE1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25364366). vm_cast_no_check (eq_refl (Some true)). Qed.
