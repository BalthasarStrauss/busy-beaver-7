(* BSIM7_4751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49513939299847 ops=20529141 p=12 *)
Lemma bsim_4751_00 : halts (TM_from_str "1RB0LC_1LC0RG_1RF1RD_0RF1LE_1LC0LE_0RB0RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20529157). vm_cast_no_check (eq_refl (Some true)). Qed.
