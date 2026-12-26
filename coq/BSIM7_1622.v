(* BSIM7_1622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110143115514706 ops=20032898 p=12 *)
Lemma bsim_1622_00 : halts (TM_from_str "1RB0LC_1LA1RF_1LD1LF_0RD0LE_1LB0RE_0LG0RB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20032914). vm_cast_no_check (eq_refl (Some true)). Qed.
