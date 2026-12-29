(* BSIM7_11905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3300150352845 ops=33941287 p=8 *)
Lemma bsim_11905_00 : halts (TM_from_str "1RB1RG_1LC0LE_1LE0RD_0RC1RD_0LF0RF_1RA0LC_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33941303). vm_cast_no_check (eq_refl (Some true)). Qed.
