(* BSIM7_5144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180762784857006 ops=27610129 p=12 *)
Lemma bsim_5144_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_---1RE_1RG0RF_1LF1LB_0RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27610145). vm_cast_no_check (eq_refl (Some true)). Qed.
