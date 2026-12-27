(* BSIM7_8618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52567642886413 ops=33066701 p=10 *)
Lemma bsim_8618_00 : halts (TM_from_str "1RB1LF_1RC1RA_0RD0RG_1RE1RB_1LA1LE_1LA0LF_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33066717). vm_cast_no_check (eq_refl (Some true)). Qed.
