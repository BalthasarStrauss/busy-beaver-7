(* BSIM7_2779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45703136294518 ops=23388254 p=12 *)
Lemma bsim_2779_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23388270). vm_cast_no_check (eq_refl (Some true)). Qed.
