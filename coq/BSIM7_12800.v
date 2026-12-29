(* BSIM7_12800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10594428817466 ops=23943020 p=12 *)
Lemma bsim_12800_00 : halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_0LA1LA_1LG0LB_1RC1RF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23943036). vm_cast_no_check (eq_refl (Some true)). Qed.
