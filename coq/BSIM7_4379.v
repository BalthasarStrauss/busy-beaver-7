(* BSIM7_4379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60308038515 ops=35110583 p=3 *)
Lemma bsim_4379_00 : halts (TM_from_str "1RB1LE_1RC1RF_0RD---_1RE1RB_1LA0RF_1RD0LG_0LE1RG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 35110599). vm_cast_no_check (eq_refl (Some true)). Qed.
