(* BSIM7_6837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138465976757071 ops=25374818 p=12 *)
Lemma bsim_6837_00 : halts (TM_from_str "1RB1LF_1RC1RF_1LD1RE_1LB0LE_1LC0RE_1LG0LA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25374834). vm_cast_no_check (eq_refl (Some true)). Qed.
