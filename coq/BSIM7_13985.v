(* BSIM7_13985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783377861 ops=23227628 p=12 *)
Lemma bsim_13985_00 : halts (TM_from_str "1RB0LC_1LA0RD_1LD1RF_0LE1RG_1RA0LC_0RC1LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
