(* BSIM7_3694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2485035352701 ops=25302770 p=4 *)
Lemma bsim_3694_00 : halts (TM_from_str "1RB0LC_1RC1LE_1LD1RF_1LA0LD_---0LA_0LG0RG_1RF0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25302786). vm_cast_no_check (eq_refl (Some true)). Qed.
