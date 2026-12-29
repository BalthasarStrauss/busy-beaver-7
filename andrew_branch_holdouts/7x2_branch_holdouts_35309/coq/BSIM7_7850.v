(* BSIM7_7850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22884920684304196 ops=501658435 p=9 *)
Lemma bsim_7850_00 : halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0LG_0LB1LC_1RD0RF_1LB0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 501658451). vm_cast_no_check (eq_refl (Some true)). Qed.
