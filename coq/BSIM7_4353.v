(* BSIM7_4353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=483639449357163 ops=32086910 p=12 *)
Lemma bsim_4353_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_1RE0LD_0RB1LD_1LD1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32086926). vm_cast_no_check (eq_refl (Some true)). Qed.
