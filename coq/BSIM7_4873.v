(* BSIM7_4873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63673094361 ops=21261182 p=8 *)
Lemma bsim_4873_00 : halts (TM_from_str "1RB0LB_0LC1LE_1RE0LD_0RC0LG_1RF1RD_1LA1RE_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21261198). vm_cast_no_check (eq_refl (Some true)). Qed.
