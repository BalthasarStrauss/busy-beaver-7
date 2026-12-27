(* BSIM7_5754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34002144223153 ops=23993540 p=12 *)
Lemma bsim_5754_00 : halts (TM_from_str "1RB---_1RC1RG_1RD0RA_1RE1RB_1RF1LF_0LB0LE_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23993556). vm_cast_no_check (eq_refl (Some true)). Qed.
