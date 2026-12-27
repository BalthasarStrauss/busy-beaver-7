(* BSIM7_4634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176985414 ops=21075990 p=12 *)
Lemma bsim_4634_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_---1LG_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
