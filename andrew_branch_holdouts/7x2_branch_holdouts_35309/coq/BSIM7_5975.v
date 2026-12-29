(* BSIM7_5975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109891 ops=88784010 p=9 *)
Lemma bsim_5975_00 : halts (TM_from_str "1RB1RE_1LC0LG_---1RD_0LA1RD_1RF1LE_1LB0RD_0RC0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.
