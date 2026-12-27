(* BSIM7_5414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25948013400809 ops=28829492 p=12 *)
Lemma bsim_5414_00 : halts (TM_from_str "1RB0LE_0RC0RD_1LA1RB_1RC0RF_1LA0LE_1RF1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28829508). vm_cast_no_check (eq_refl (Some true)). Qed.
