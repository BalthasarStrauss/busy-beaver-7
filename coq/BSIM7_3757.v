(* BSIM7_3757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25011228671 ops=32860012 p=8 *)
Lemma bsim_3757_00 : halts (TM_from_str "1RB1RB_1LC0RC_1RF1RD_1LA1LE_0LD0LE_1RA0RG_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32860028). vm_cast_no_check (eq_refl (Some true)). Qed.
