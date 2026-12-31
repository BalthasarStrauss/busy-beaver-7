(* BSIM7_16383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776746894320 ops=21583540 p=12 *)
Lemma bsim_16383_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LB0LE_1LA0RB_1LG1LF_1LC1RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21583556). vm_cast_no_check (eq_refl (Some true)). Qed.
