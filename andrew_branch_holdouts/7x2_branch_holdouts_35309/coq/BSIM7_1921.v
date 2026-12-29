(* BSIM7_1921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407538000353 ops=7700072 p=12 *)
Lemma bsim_1921_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_1RE0LE_1RF---_1RG0RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7700088). vm_cast_no_check (eq_refl (Some true)). Qed.
