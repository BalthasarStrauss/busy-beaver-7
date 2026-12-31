(* BSIM7_16967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7070884731419 ops=23464731 p=8 *)
Lemma bsim_16967_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1LD_0LE1LE_0RC1LD_---0RA_1RE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464747). vm_cast_no_check (eq_refl (Some true)). Qed.
