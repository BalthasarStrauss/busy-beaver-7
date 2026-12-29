(* BSIM7_15388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97172628615263 ops=21326923 p=12 *)
Lemma bsim_15388_00 : halts (TM_from_str "1RB1LG_1RC0LB_1LD0RC_1LE1LB_1LF1LC_0LA1RD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21326939). vm_cast_no_check (eq_refl (Some true)). Qed.
