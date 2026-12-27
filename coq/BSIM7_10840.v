(* BSIM7_10840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108282003550975 ops=45555249 p=7 *)
Lemma bsim_10840_00 : halts (TM_from_str "1RB1LC_1RC0LB_1LD0RC_1LE1LB_1LF---_0RG1RF_1RA1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 45555265). vm_cast_no_check (eq_refl (Some true)). Qed.
