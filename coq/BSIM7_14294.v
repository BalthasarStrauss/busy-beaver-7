(* BSIM7_14294.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14294) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632995 ops=24826835 p=12 *)
Lemma bsim_14294_00 : halts (TM_from_str "1RB1LC_1RC0LE_0RD0LG_1RE0RA_1LB0RF_0LG---_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
