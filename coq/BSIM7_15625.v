(* BSIM7_15625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3520237222997 ops=26883958 p=8 *)
Lemma bsim_15625_00 : halts (TM_from_str "1RB1LG_1LC1RD_---0RD_1RG1RE_1LF1RB_1LA0LE_0LF0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26883974). vm_cast_no_check (eq_refl (Some true)). Qed.
