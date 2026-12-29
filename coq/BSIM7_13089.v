(* BSIM7_13089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=230201497770062 ops=36131675 p=12 *)
Lemma bsim_13089_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LA0RB_1LG1LE_1RF0LE_1LF0RC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36131691). vm_cast_no_check (eq_refl (Some true)). Qed.
