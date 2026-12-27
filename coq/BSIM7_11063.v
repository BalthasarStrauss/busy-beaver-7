(* BSIM7_11063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90293027127 ops=26520911 p=12 *)
Lemma bsim_11063_00 : halts (TM_from_str "1RB0LE_0LC1RG_0RF1RD_1RE1LA_1LD0RC_1LF0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26520927). vm_cast_no_check (eq_refl (Some true)). Qed.
