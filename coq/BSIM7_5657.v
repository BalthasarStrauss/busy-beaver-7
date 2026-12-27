(* BSIM7_5657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039984674926 ops=35728400 p=12 *)
Lemma bsim_5657_00 : halts (TM_from_str "1RB0RG_1RC1RA_1RD0LF_0LE0RE_---1RF_1LG1LF_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728416). vm_cast_no_check (eq_refl (Some true)). Qed.
