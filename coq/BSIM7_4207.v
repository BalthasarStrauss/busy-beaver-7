(* BSIM7_4207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=310337794199 ops=26825858 p=4 *)
Lemma bsim_4207_00 : halts (TM_from_str "1RB0LB_1LC0LD_1RD0LD_1LA0RE_1RD1RF_1RG---_0RB0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26825874). vm_cast_no_check (eq_refl (Some true)). Qed.
