(* BSIM7_11705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31864531347934 ops=22618169 p=12 *)
Lemma bsim_11705_00 : halts (TM_from_str "1RB1LE_0RC1LB_1RD0RG_0LA0RB_0LF---_1LG1LF_0LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22618185). vm_cast_no_check (eq_refl (Some true)). Qed.
