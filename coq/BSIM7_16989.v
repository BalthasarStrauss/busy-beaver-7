(* BSIM7_16989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18051127260855 ops=21622210 p=12 *)
Lemma bsim_16989_00 : halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0RC1LE_0LG1LC_0RE0RG_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21622226). vm_cast_no_check (eq_refl (Some true)). Qed.
