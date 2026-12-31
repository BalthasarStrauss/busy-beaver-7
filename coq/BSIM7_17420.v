(* BSIM7_17420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79448771278991 ops=24316483 p=12 *)
Lemma bsim_17420_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1RG_0RA0RF_1LG0RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24316499). vm_cast_no_check (eq_refl (Some true)). Qed.
