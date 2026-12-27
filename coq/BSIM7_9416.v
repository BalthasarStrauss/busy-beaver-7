(* BSIM7_9416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119646549962288 ops=42292898 p=4 *)
Lemma bsim_9416_00 : halts (TM_from_str "1RB0RD_0RC0RB_1LD0RF_0LE0LG_1RF1LA_1RA---_0LC0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 42292914). vm_cast_no_check (eq_refl (Some true)). Qed.
