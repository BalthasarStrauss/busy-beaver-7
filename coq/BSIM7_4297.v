(* BSIM7_4297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31011441552 ops=23921357 p=12 *)
Lemma bsim_4297_00 : halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE0LF_1LB0LC_1LE0LG_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23921373). vm_cast_no_check (eq_refl (Some true)). Qed.
