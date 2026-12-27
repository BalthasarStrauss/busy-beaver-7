(* BSIM7_10889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156684620709528 ops=45901832 p=8 *)
Lemma bsim_10889_00 : halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_1RE1LE_1RA0RC_1RG0RA_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45901848). vm_cast_no_check (eq_refl (Some true)). Qed.
