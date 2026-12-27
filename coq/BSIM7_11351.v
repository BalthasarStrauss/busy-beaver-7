(* BSIM7_11351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89614956381 ops=46987433 p=12 *)
Lemma bsim_11351_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_0LE1LD_0RB1LA_1RG1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46987449). vm_cast_no_check (eq_refl (Some true)). Qed.
