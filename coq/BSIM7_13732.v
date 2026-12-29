(* BSIM7_13732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186788414 ops=21075990 p=12 *)
Lemma bsim_13732_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RF0RD_1LD1LE_1RC1RF_---0LG_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
