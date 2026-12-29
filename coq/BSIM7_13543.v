(* BSIM7_13543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59019240047 ops=26850924 p=12 *)
Lemma bsim_13543_00 : halts (TM_from_str "1RB1RD_1RC1LE_0RD1RB_1LD0LA_1RF0LB_---1RG_0RF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26850940). vm_cast_no_check (eq_refl (Some true)). Qed.
