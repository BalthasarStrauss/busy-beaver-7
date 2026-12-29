(* BSIM7_4397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15805942051 ops=50237482 p=4 *)
Lemma bsim_4397_00 : halts (TM_from_str "1RB0LG_0RC0RG_1LD1RB_0LE0LD_1LF0LC_0RA1LB_1RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 50237498). vm_cast_no_check (eq_refl (Some true)). Qed.
