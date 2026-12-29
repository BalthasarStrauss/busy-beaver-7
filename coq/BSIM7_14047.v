(* BSIM7_14047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176985090 ops=21075990 p=12 *)
Lemma bsim_14047_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_1LC1LG_1RB1LE_1RC0RC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
