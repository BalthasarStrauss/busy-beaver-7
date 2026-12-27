(* BSIM7_8275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19749917695869 ops=38864518 p=6 *)
Lemma bsim_8275_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LD0LC_1RB0LE_1RA1RF_0RD1RG_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38864534). vm_cast_no_check (eq_refl (Some true)). Qed.
