(* BSIM7_13062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923342913142 ops=33065193 p=12 *)
Lemma bsim_13062_00 : halts (TM_from_str "1RB0LC_1RC1RA_1LD0RG_---1RE_0LF1LE_1LA1RF_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
