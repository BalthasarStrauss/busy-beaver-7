(* BSIM7_10923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=627385714126 ops=46091942 p=8 *)
Lemma bsim_10923_00 : halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1RD1LE_0RB0RF_---1LE_1RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46091958). vm_cast_no_check (eq_refl (Some true)). Qed.
