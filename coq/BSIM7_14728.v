(* BSIM7_14728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174032932885 ops=25778892 p=12 *)
Lemma bsim_14728_00 : halts (TM_from_str "1RB0RB_1RC0RG_1LD1RF_1RA1LE_0LA1LF_0RD0LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25778908). vm_cast_no_check (eq_refl (Some true)). Qed.
