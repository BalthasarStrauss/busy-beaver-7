(* BSIM7_6907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27645116643098 ops=34528392 p=8 *)
Lemma bsim_6907_00 : halts (TM_from_str "1RB0RG_1RC1LF_1LD1LC_1RE0LC_---1RF_0LD0RA_0RC1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34528408). vm_cast_no_check (eq_refl (Some true)). Qed.
