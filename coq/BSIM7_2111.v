(* BSIM7_2111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74898682061708 ops=29969675 p=12 *)
Lemma bsim_2111_00 : halts (TM_from_str "1RB0RF_0RC1RF_1RD1RG_0RE---_1LA1LE_0RG0LG_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29969691). vm_cast_no_check (eq_refl (Some true)). Qed.
