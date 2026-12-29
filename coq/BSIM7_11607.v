(* BSIM7_11607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18838258333 ops=37800828 p=12 *)
Lemma bsim_11607_00 : halts (TM_from_str "1RB1RG_0RC0RC_1LD0LE_1RE1RF_0RA1LC_---1RA_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37800844). vm_cast_no_check (eq_refl (Some true)). Qed.
