(* BSIM7_2061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63245543889075 ops=29473119 p=10 *)
Lemma bsim_2061_00 : halts (TM_from_str "1RB1LA_0RC1LE_0RD1RF_1LA0RA_---0LA_1RC0RG_1RE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29473135). vm_cast_no_check (eq_refl (Some true)). Qed.
