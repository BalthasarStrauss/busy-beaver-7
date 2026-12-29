(* BSIM7_14040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241863004863251 ops=20505244 p=12 *)
Lemma bsim_14040_00 : halts (TM_from_str "1RB1RC_0RC1RE_1LD1LE_1LA1LB_1RF0LD_---0RG_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
