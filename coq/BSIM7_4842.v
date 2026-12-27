(* BSIM7_4842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76148044073 ops=30826025 p=12 *)
Lemma bsim_4842_00 : halts (TM_from_str "1RB1LA_1RC1RE_1RD1LF_1LA1RC_---1RF_0LC0RG_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30826041). vm_cast_no_check (eq_refl (Some true)). Qed.
