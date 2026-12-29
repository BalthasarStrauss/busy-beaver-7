(* BSIM7_3565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583059906139 ops=31111467 p=12 *)
Lemma bsim_3565_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE1LG_1RF1LE_1RE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111483). vm_cast_no_check (eq_refl (Some true)). Qed.
