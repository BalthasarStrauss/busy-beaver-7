(* BSIM7_1222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973690354264 ops=20565814 p=8 *)
Lemma bsim_1222_00 : halts (TM_from_str "1RB1LG_1RC0RF_1RD1LE_1LC---_1LA0LC_0RB1RF_1RG1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20565830). vm_cast_no_check (eq_refl (Some true)). Qed.
