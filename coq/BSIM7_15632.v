(* BSIM7_15632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25535963211357 ops=26908761 p=8 *)
Lemma bsim_15632_00 : halts (TM_from_str "1RB---_0RC1RA_1RD1LD_1RE0RD_1RF0RG_1LG0LF_1RB0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26908777). vm_cast_no_check (eq_refl (Some true)). Qed.
